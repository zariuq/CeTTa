; The optional string declarations of MM0. The specification supplies a
; closed expression. The proof file supplies definitions, including local
; ones, before the matching input or output marker. Only a successful
; check of both complete files can publish the output bytes.
!(import! &self "mm0_session.metta")
!(import! &self str)
!(bind! &mm0-string:remaining (new-state 0))
!(bind! &mm0-string:outputs (new-state ()))

(= (mm0-string:check $kind $expression $source)
   (let* (($_budget (change-state! &mm0-string:remaining (get-state &checker:budget)))
          ($before (get-state &mm0-session:place))
          ($type (mm0-session:typecheck-expr $expression () () $before)))
     (case $type
       (((Ty "string" false)
         (case (mm0-string:value $expression ())
           (((Bytes $bytes)
             (if (== $kind input)
                 (if (== $source $bytes) true (mm0-string:mismatch $source $bytes))
                 (let* (($all (get-state &mm0-string:outputs))
                        ($_kept (change-state! &mm0-string:outputs (cons $bytes $all))))
                   true)))
            ($_ (checker:is-wrong ExpectedString)))))
        ($_ (checker:is-wrong ExpectedString))))))

; Report an offset without copying either untrusted string to the terminal.
; The end of the shorter string counts as a difference if it is a prefix.
(= (mm0-string:mismatch $source $bytes)
   (let* (($m (str:byte-length $source)) ($n (str:byte-length $bytes))
          ($at (mm0-string:difference $source $bytes 0 (min $m $n))))
     (checker:is-wrong (InputMismatch $at (source-bytes $m) (witness-bytes $n)))))
(= (mm0-string:difference $a $b $lo $hi)
   (if (== $lo $hi) $lo
       (let* (($width (- $hi $lo)) ($mid (+ $lo (/ (- $width (% $width 2)) 2))) ($next (+ $mid 1)))
         (if (== (str:byte-slice $a $lo $next) (str:byte-slice $b $lo $next))
             (mm0-string:difference $a $b $next $hi)
             (mm0-string:difference $a $b $lo $mid)))))

(= (mm0-string:report $verdict $fields)
   (case ($verdict (get-state &mm0-string:outputs))
     ((((Accepted $_n) (cons $last $earlier))
       (let $bytes (map-atom (reverse (cons $last $earlier)) $s (union-atom () (str:byte-values $s)))
         (append $fields ((output-bytes $bytes)))))
      ($_ $fields))))

; A definition binds its actual arguments in the caller's environment.
; Resolve only those used by the body. The order checks on definitions
; exclude recursion, but an expansion can still duplicate work.
(= (mm0-string:value $expression $stack)
   (let $n (get-state &mm0-string:remaining)
     (if (not (== (checker:wrong) none)) wrong
         (if (== $n 0) (checker:is-wrong (Limited budget))
             (let $_one (change-state! &mm0-string:remaining (- $n 1))
               (case $expression
                 (((Var $x)
                   (case $stack
                     (((cons $arguments $outer)
                       (case (mm0-session:assoc $x $arguments)
                         (((Some $a) (mm0-string:value $a $outer))
                          (none (checker:is-wrong (UnknownVariable $x))))))
                      (() (checker:is-wrong (UnknownVariable $x))))))
                  ((App $name $args)
                   (case (mm0-session:get-term $name (get-state &mm0-session:place))
                     (((TermDecl $_ $_place $binders $_sort () (Some $body))
                       (let $actuals (mm0-session:zip (mm0-session:binder-names $binders) $args)
                         (mm0-string:value $body (cons $actuals $stack))))
                      ((TermDecl $_ $_place $_binders $sort () none)
                       (mm0-string:primitive $name $sort $args $stack))
                      ($_ (checker:is-wrong (NotStringTerm $name)))))))))))))

(= (mm0-string:primitive $name $sort $args $stack)
   (case ($name $sort $args)
     ((("s0" "string" ()) (Bytes ""))
      (("s1" "string" ($c))
       (case (mm0-string:value $c $stack)
         (((Byte $n) (Bytes (str:from-bytes ($n)))) ($_ (checker:is-wrong (NotStringTerm $name))))))
      (("sadd" "string" ($left $right))
       (let* (($a (mm0-string:value $left $stack)) ($b (mm0-string:value $right $stack)))
         (case ($a $b)
           ((((Bytes $s) (Bytes $t)) (Bytes (str:concat $s $t)))
            ($_ (checker:is-wrong (NotStringTerm $name)))))))
      (("ch" "char" ($hi $lo))
       (let* (($a (mm0-string:value $hi $stack)) ($b (mm0-string:value $lo $stack)))
         (case ($a $b)
           ((((Nibble $h) (Nibble $l)) (Byte (+ (* 16 $h) $l)))
            ($_ (checker:is-wrong (NotStringTerm $name)))))))
      (($x "hex" ())
       (let $digit (if (and (str:starts-with $x "x") (== (str:byte-length $x) 2))
                       (str:find-index (str:byte-slice $x 1 2) "0123456789abcdef") -1)
         (if (< $digit 0) (checker:is-wrong (NotStringTerm $x)) (Nibble $digit))))
      ($_ (checker:is-wrong (NotStringTerm $name))))))
