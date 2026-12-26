; (dk:source-parser) is the parser of langdef/dedukti/DkSyntax.module, for repeated use.
; (dk:load-file parser path) returns (dk:module session last-result). A file
; takes its module name from its basename. (dk:read-text session parser text)
; and (dk:read-file session parser path) add source entries in the same theory.
; #INFER and a successful positive typing assertion return live typing handles.
; A stop identifies its zero-based entry index. Earlier declarations remain
; available. Release the parser with (langdef:close-parser parser).
!(import! &self "checker_session.metta")

(= (dk:source-parser) (checker:source-parser "dedukti/DkSyntax.module" "Syntax" "DkFile"))
(= (dk:read-file $s $parser $path)
   (let $text (fs:read-text $path) (dk:read-text $s $parser $text)))
(= (dk:read-text $s $parser $text)
   (case (dk:text-lines $parser $text) (((DkFileLines $lines) (dk:lines $s $lines 0 ())) ($stop $stop))))
; (DkFileLines ENTRIES), the entries of a text as trees, or (dk:parse-failed WHY) if it is none of Dedukti's. WHY is
; what the parser says, or (At BYTE TEXT) with what goes wrong at this byte. The text is read in parts that end with an
; entry. So it is the longest entry that decides how much memory the parser needs, and not the text.
(= (dk:text-lines $parser $text)
   (case (dk:mask $text)
     (((dk:parse-failed $why) (dk:parse-failed $why))
      ($source (let* (($nul (str:from-codepoints (0))) ($parts (str:split $nul $source))) (dk:part-lines $parser $text $parts 0 ()))))))
; The parts from the byte AT on. DONE has the entries before them, the last one first.
(= (dk:part-lines $parser $text $parts $at $done)
   (if (== $parts ()) (let $lines (dk:turned $done ()) (DkFileLines $lines))
     (let* ((($part $more) (decons-atom $parts)) ($end (+ $at (str:byte-length $part))))
       (case (dk:parsed (checker:parse $parser $part))
         (((DkFileLines $lines) (let $all (dk:turned $lines $done) (dk:part-lines $parser $text $more $end $all)))
          ((dk:parse-failed $answer) (let $why (dk:of-text $answer $text $at) (dk:parse-failed $why))))))))
; What is said of a part that begins at the byte AT is said of the whole text.
(= (dk:of-text $answer $text $at)
   (case $answer
     (((ParserRejectedV1 $character $byte $words)
       (let* (($c (+ $character (dk:characters $text $at))) ($b (+ $byte $at))) (ParserRejectedV1 $c $b $words)))
      ((ParserLexicalRejectedV1 $character $byte $why)
       (let* (($c (+ $character (dk:characters $text $at))) ($b (+ $byte $at))) (ParserLexicalRejectedV1 $c $b $why)))
      ((NoTree $byte $words) (let $b (+ $byte $at) (NoTree $b $words)))
      ((NoWord $byte) (let $b (+ $byte $at) (NoWord $b)))
      ((NoText $byte) (let $b (+ $byte $at) (NoText $b)))
      ($_ $answer))))
(= (dk:characters $text $at) (str:codepoint-count (str:byte-slice $text 0 $at)))
; A session has made the tree already.
(= (dk:parsed $answer)
   (case $answer
     (((ParserAcceptedV1 ($tree) $_span) (dk:tree $tree)) ((Tree $tree) $tree) ($_ (dk:parse-failed $answer)))))

; What a mark means depends on where it stands, so the text is cut at every
; mark and its pieces are read from the left, as Dedukti's lexer reads them:
; what begins inside a comment, string, quoted name or pragma begins nothing.
; The runtime block-comment lexer recognizes the outer pair of a comment. The
; delimiters inside are masked with equal-sized spaces, so the GSLT sees
; exactly its bounds and reports positions in the original UTF-8 input. Quoted
; tokens keep their bytes. The GSLT has no form for a pragma, so all of it is
; masked but the ends of its lines. It is an entry of its own. A character of
; code 0 is put behind each full stop where an entry ends (dk:shown).
(= (dk:mask $text)
   (let $nul (str:from-codepoints (0))
     (case (str:find $text $nul)
       (((TextNotFound $_why)
         (let* (($all (str:join "" ("-" $text "\n"))) ($cut (dk:cut $nul $all (dk:letters))) ($pieces (str:split $nul $cut)))
           (dk:mask-pieces $pieces (Code True) () 0 0)))
        ($at (dk:parse-failed (At $at "a character of code 0")))))))
; While the text is cut, a character of code 0 and a letter stand for a mark. "{|}" and "(;)"
; begin with the first mark of the two that are in them.
(= (dk:letters) ("N" "n" "C" "c" "S" "P"))
(= (dk:mark $letter) (case $letter (("N" "{|") ("n" "|}") ("C" "(;") ("c" ";)") ("S" "\"") ("P" "#") ($_ ""))))
(= (dk:cut $nul $text $letters)
   (if (== $letters ()) $text
     (let* ((($letter $more) (decons-atom $letters)) ($mark (dk:mark $letter)) ($parts (str:split $mark $text))
            ($sign (str:concat $nul $letter)) ($cut (str:join $sign $parts)))
       (dk:cut $nul $cut $more))))
; The pieces are masked from the left. The state before one is (Code BETWEEN), where BETWEEN says
; whether an entry can begin there, (Comment DEPTH BETWEEN), (String ESCAPED), where ESCAPED says
; whether a quotation mark there is one of the string, Name, Pragma, or (Wrong WHY) when the text
; is none of Dedukti's. (Masked TEXT STATE) is what a piece becomes and the state behind it. The piece begins at the
; byte AT, and FROM is where the last one began that stood in code: there begins what is not closed.
(= (dk:mask-pieces $pieces $state $done $at $from)
   (if (== $pieces ()) (dk:masked $state $done $from)
     (let* ((($piece $more) (decons-atom $pieces)) ($mark (dk:mark (str:byte-slice $piece 0 1))) ($text (str:byte-slice $piece 1 (str:byte-length $piece)))
            ((Masked $shown $next) (dk:mask-piece $state $mark $text)) ($all (cons-atom $shown $done))
            ($end (+ $at (str:byte-length (str:concat $mark $text)))) ($begun (case $state (((Code $_between) $at) ($_ $from)))))
       (dk:mask-pieces $more $next $all $end $begun))))
(= (dk:masked $state $done $from)
   (case $state
     (((Code $_between) (let $texts (dk:turned $done ()) (str:join "" $texts)))
      ((Comment $_depth $_between) (dk:parse-failed (At $from "unterminated comment")))
      ((String $_escaped) (dk:parse-failed (At $from "unterminated string")))
      (Pragma (dk:parse-failed (At $from "unterminated pragma")))
      ((Wrong $why) (dk:parse-failed (At $from $why))))))
(= (dk:turned $list $done)
   (if (== $list ()) $done (let* ((($one $more) (decons-atom $list)) ($all (cons-atom $one $done))) (dk:turned $more $all))))
(= (dk:mask-piece (Code $between) $mark $text)
   (let $all (str:concat $mark $text)
     (if (== $mark "(;") (Masked $all (Comment 1 $between))
       (if (== $mark "\"") (let $state (dk:in-string $text) (Masked $all $state))
         (if (== $mark "{|") (let $state (dk:in-name $text) (Masked $all $state))
           (if (and (== $mark "#") (not (dk:begins $text (dk:commands))))
               (if $between (dk:mask-pragma $all) (Masked $all (Wrong "a pragma inside an entry")))
               (dk:shown "" $all $between)))))))
(= (dk:mask-piece (Comment $depth $between) $mark $text)
   (if (== $mark "(;") (let* (($all (str:concat "  " $text)) ($deeper (+ $depth 1))) (Masked $all (Comment $deeper $between)))
     (if (and (== $mark ";)") (> $depth 1))
         (let* (($all (str:concat "  " $text)) ($outer (- $depth 1))) (Masked $all (Comment $outer $between)))
         (if (== $mark ";)") (dk:shown $mark $text $between)
             (let $all (str:concat $mark $text) (Masked $all (Comment $depth $between)))))))
(= (dk:mask-piece (String $escaped) $mark $text)
   (if (and (== $mark "\"") (not $escaped)) (dk:shown $mark $text False)
       (let* (($all (str:concat $mark $text)) ($state (dk:in-string $text))) (Masked $all $state))))
(= (dk:mask-piece Name $mark $text)
   (if (or (== $mark "|}") (and (== $mark "{|") (str:starts-with $text "}"))) (dk:shown $mark $text False)
       (let* (($all (str:concat $mark $text)) ($state (dk:in-name $text))) (Masked $all $state))))
(= (dk:mask-piece Pragma $mark $text) (dk:mask-pragma (str:concat $mark $text)))
(= (dk:mask-piece (Wrong $why) $mark $text) (Masked $text (Wrong $why)))
; A piece that is code behind its first bytes. A full stop with nothing or with a blank behind it is no part of a name,
; and ends an entry. BETWEEN says whether an entry can begin where the code does.
(= (dk:shown $first $code $between)
   (let* (($seen (str:trim $code)) ($after (if (== $seen "") $between (str:ends-with $seen ".")))
          ($nul (str:from-codepoints (0))) ($marked (dk:marked $code $nul (" " "\t" "\r" "\n"))) ($all (str:concat $first $marked)))
     (Masked $all (Code $after))))
(= (dk:marked $code $nul $blanks)
   (if (== $blanks ()) $code
     (let* ((($blank $more) (decons-atom $blanks)) ($stops (str:split (str:concat "." $blank) $code))
            ($sign (str:join "" ("." $nul $blank))) ($cut (str:join $sign $stops)))
       (dk:marked $cut $nul $more))))
(= (dk:in-string $text) (let* (($n (str:byte-length $text)) ($escaped (dk:escapes $text $n))) (String $escaped)))
; Whether an odd number of backslashes ends at this byte.
(= (dk:escapes $text $n)
   (if (== $n 0) False
     (if (== (str:byte-slice $text (- $n 1) $n) "\\") (let $before (dk:escapes $text (- $n 1)) (not $before)) False)))
(= (dk:in-name $text) (case (str:find $text "\n") (((TextNotFound $_why) Name) ($_at (Wrong "unterminated quoted name")))))
; A # begins a command or a pragma: any text up to a full stop before a blank
; or the end of a line.
(= (dk:commands) ("NAME" "REQUIRE" "EVAL" "INFER" "CHECK" "ASSERT" "PRINT" "GDT"))
(= (dk:begins $s $words)
   (if (== $words ()) False
     (let ($word $more) (decons-atom $words) (if (str:starts-with $s $word) True (dk:begins $s $more)))))
(= (dk:mask-pragma $text)
   (let* (($n (str:byte-length $text)) ($blank (dk:least (dk:find $text ". " $n) (dk:find $text ".\t" $n)))
          ($line (dk:least (dk:find $text ".\r" $n) (dk:find $text ".\n" $n))) ($stop (dk:least $blank $line)))
     (if (== $stop $n) (let $hidden (dk:blank $text) (Masked $hidden Pragma))
       (let* (($end (+ $stop 1)) ($hidden (dk:blank (str:byte-slice $text 0 $end))) ($code (str:byte-slice $text $end $n)))
         (dk:shown $hidden $code True)))))
(= (dk:find $s $needle $end)
   (case (str:find $s $needle) (((TextNotFound $why) $end) ($pos $pos))))
(= (dk:least $m $n) (if (< $m $n) $m $n))
; As many blanks as the text has bytes, on as many lines.
(= (dk:blank $text) (let* (($lines (str:split "\n" $text)) ($blank (dk:blank-lines $lines))) (str:join "\n" $blank)))
(= (dk:blank-lines $lines)
   (if (== $lines ()) ()
     (let* ((($line $more) (decons-atom $lines)) ($n (str:byte-length $line)) ($blanks (dk:blanks " " $n)) ($rest (dk:blank-lines $more)))
       (cons-atom $blanks $rest))))
(= (dk:blanks $some $n)
   (if (< (str:byte-length $some) $n) (let $more (str:concat $some $some) (dk:blanks $more $n)) (str:byte-slice $some 0 $n)))

; Strip parser locations and leave every identifier as its original string.
(= (dk:tree (LbnfAstNodeV1 $cat $label $span $children))
   (let* (($head (str:string->symbol $label)) ($tail (dk:children $children)))
     (cons-atom $head $tail)))
(= (dk:tree (LbnfAstListV1 $cat $span $children)) (dk:children $children))
(= (dk:tree (LbnfAstTokenV1 $cat $kind $value $pos $span $raw))
   (let $codes (dk:codes $raw) (str:from-codepoints $codes)))
(= (dk:children LNil) ())
(= (dk:children (LCons $v $rest))
   (let* (($h (dk:tree $v)) ($t (dk:children $rest))) (cons-atom $h $t)))
(= (dk:codes (bnf-v1:text-nil)) ())
(= (dk:codes (bnf-v1:text-cons $c $rest))
   (let $tail (dk:codes $rest) (cons-atom $c $tail)))

; A plan carries only node constructors and commands. The receiving guest owns
; every typing decision, signature extension, and new proof occurrence.
(= (dk:run $s (dk:val $v)) $v)
(= (dk:run $s (dk:invalid $why)) (tcalc:refused $why))
(= (dk:run $s (dk:unsupported $why)) (tcalc:incomplete $why))
(= (dk:run $s (dk:op $action $code $plans))
   (case (dk:operands $s $plans)
     (((dk:ready $args) (dk:issue $s $action $code $args))
      ($stop $stop))))
(= (dk:operands $s $plans)
   (if (== $plans ()) (dk:ready ())
     (let* ((($h $t) (decons-atom $plans)) ($v (dk:run $s $h)))
       (case $v
         (((tcalc:refused $why) $v) ((tcalc:incomplete $why) $v) ((tcalc:unavailable $why) $v)
          ($arg (case (dk:operands $s $t)
                  (((dk:ready $rest) (dk:ready (cons-atom $arg $rest))) ($stop $stop)))))))))
(= (dk:issue $s build $op $args) (tcalc:node $s $op $args))
(= (dk:issue $s type $op $args) (tcalc:infer $s $op $args))
(= (dk:issue $s declare $op $args) (tcalc:declare $s $op $args))
(= (dk:issue $s inspect $op $args) (tcalc:inspect $s $op $args))

(= (dk:id (DkIdPlain $name)) $name)
(= (dk:id (DkIdSid $name)) $name)
(= (dk:name-plan $name $scope $index)
   (if (== $scope ()) (dk:op build CONST ((dk:val $name)))
     (let ($v $rest) (decons-atom $scope)
       (case $v
         (((dk:pv $n $i $annotation) (if (== $name $n) (dk:op build PVAR ((dk:val $i)))
                                             (dk:name-plan $name $rest $index)))
          ($binder (if (== $name $binder) (dk:op build DB ((dk:val $index)))
                                          (dk:name-plan $name $rest (+ $index 1)))))))))
(= (dk:qualified $text $quoted-module)
   (let* (($n (str:byte-length $text)) ($sep (if $quoted-module "|}." "."))
          ($pos (str:find $text $sep))
          ($module (str:byte-slice $text (if $quoted-module 2 0) $pos))
          ($id (str:byte-slice $text (+ $pos (str:byte-length $sep)) $n)))
     (dk:op build GCONST ((dk:val $module) (dk:val $id)))))

(= (dk:term $tree $scope)
   (case $tree
     (((DkTermA $a) (dk:term $a $scope))
      ((DkApp $f $args) (dk:application (dk:term $f $scope) $args $scope))
      ((DkSType) (dk:op build TYPE ()))
      ((DkSId $name) (dk:name-plan (dk:id $name) $scope 0))
      ((DkSParen $t) (dk:term $t $scope))
      ((DkSQid (DkQualPlain $text)) (dk:qualified $text False))
      ((DkSQid (DkQualSid $text)) (dk:qualified $text False))
      ((DkSQid (DkQualSidQ $text)) (dk:qualified $text True))
      ((DkSQid (DkQualSidQSid $text)) (dk:qualified $text True))
      ((DkLam $name $body) (dk:op build ULAM ((dk:term $body (cons-atom (dk:id $name) $scope)))))
      ((DkLamTyped $name $dom $body) (dk:binder LAM (dk:id $name) $dom $body $scope))
      ((DkPiNamed $name $dom $body) (dk:binder "PI" (dk:id $name) $dom $body $scope))
      ((DkPiNamedParen $name $dom $body) (dk:binder "PI" (dk:id $name) $dom $body $scope))
      ((DkArrow $dom $body) (dk:binder "PI" dk:anonymous $dom $body $scope))
      ((DkLet $name $dom $rhs $body)
       (dk:op build AP ((dk:binder LAM (dk:id $name) $dom $body $scope) (dk:term $rhs $scope))))
      ($other (dk:unsupported "Dedukti term form")))))
(= (dk:application $f $args $scope)
   (if (== $args ()) $f
     (let ($x $xs) (decons-atom $args)
       (dk:application (dk:op build AP ($f (dk:term $x $scope))) $xs $scope))))
(= (dk:binder $op $name $domain $body $scope)
   (dk:op build $op ((dk:term $domain $scope) (dk:term $body (cons-atom $name $scope)))))
(= (dk:params $op $params $body $scope)
   (if (== $params ()) (dk:term $body $scope)
     (let ((DkParamDecl $name $dom) $rest) (decons-atom $params)
       (dk:op build $op ((dk:term $dom $scope) (dk:params $op $rest $body (cons-atom (dk:id $name) $scope)))))))

(= (dk:infer-plan $t) (dk:op type INFER ((dk:op build EMPTY ()) $t)))
(= (dk:check-plan $t $ty) (dk:op type CHECK ((dk:op build EMPTY ()) $t $ty)))
(= (dk:declaration $s $op $id $params $type)
   (let* (($name (dk:id $id)) ($ty (dk:params "PI" $params $type ())))
     (dk:run $s (dk:op declare $op ((dk:val $name) (dk:infer-plan $ty))))))
(= (dk:definition $s $op $id $params $type $body)
   (let* (($name (dk:id $id)) ($tm (dk:params LAM $params $body ())))
     (case $type
       (((DkType $explicit)
         (let $ty (dk:params "PI" $params $explicit ())
           (dk:run $s (dk:op declare $op ((dk:val $name) (dk:infer-plan $ty) (dk:check-plan $tm $ty))))))
        ((DkNoType)
         (let $proof (dk:run $s (dk:infer-plan $tm))
           (case $proof
             (((tcalc:refused $why) $proof) ((tcalc:incomplete $why) $proof) ((tcalc:unavailable $why) $proof)
              ($p (dk:run $s (dk:op declare $op ((dk:val $name)
                     (dk:infer-plan (dk:op inspect TYPEOF ((dk:val $p)))) (dk:val $p)))))))))))))

(= (dk:lines $s $lines $index $previous)
   (if (== $lines ()) (dk:checked $previous)
     (let* ((($line $rest) (decons-atom $lines)) ($v (dk:line $s $line)))
       (case $v
         (((tcalc:refused $why) (dk:stopped $index $v))
          ((tcalc:incomplete $why) (dk:stopped $index $v))
          ((tcalc:unavailable $why) (dk:stopped $index $v))
          ($ok (dk:lines $s $rest (+ $index 1) $ok)))))))
(= (dk:line $s $tree)
   (case $tree
     (((DkLineDecl $id $ps $ty) (dk:declaration $s DECLARE $id $ps $ty))
      ((DkLineDeclDef $id $ps $ty) (dk:declaration $s DEFINABLE $id $ps $ty))
      ((DkLineDeclInj $id $ps $ty) (dk:declaration $s INJECTIVE $id $ps $ty))
      ((DkLineDeclPrv $id $ps $ty) (dk:declaration $s PRIVATE $id $ps $ty))
      ((DkLineDeclPrvInj $id $ps $ty) (dk:declaration $s PRIVATE_INJECTIVE $id $ps $ty))
      ((DkLineDef $id $ps $ty $body) (dk:definition $s DEFINE $id $ps $ty $body))
      ((DkLineThm $id $ps $ty $body) (dk:definition $s THEOREM $id $ps $ty $body))
      ((DkLineInfer $tm) (dk:run $s (dk:infer-plan (dk:term $tm ()))))
      ((DkLineEval $tm) (dk:run $s (dk:op inspect NF ((dk:infer-plan (dk:term $tm ()))))))
      ((DkLineName $obsolete) True)
      ((DkLineRules $rules) (dk:run $s (dk:op declare INSTALL_GROUP (dk:rule-plans $rules))))
      ((DkLineConvert $mode $lhs $rhs)
       (dk:converted $mode (dk:run $s (dk:op inspect EQUAL
         ((dk:infer-plan (dk:term $lhs ())) (dk:infer-plan (dk:term $rhs ())))))))
      ((DkLineRequire $kw $id) (dk:run $s (dk:op inspect REQUIRE ((dk:val (dk:id $id))))))
      ((DkLineCheck $mode $tm $ty)
       (dk:test-result $mode (dk:run $s (dk:check-plan (dk:term $tm ()) (dk:term $ty ())))))
      ($other (tcalc:incomplete "Dedukti source command")))))

(= (dk:test-result $mode $result)
   (case $result
     (((tcalc:incomplete $why) $result) ((tcalc:unavailable $why) $result)
      ($answer (let $no (case $result (((tcalc:refused $why) True) ($yes False)))
                (case $mode
                  (((DkAssertNot) (if $no True (tcalc:refused "negated assertion holds")))
                   ((DkCheck) (if $no False True)) ((DkCheckNot) $no)
                   ($assert $result))))))))

(= (dk:converted $mode $value)
   (case $value
     ((0 (dk:test-result $mode (tcalc:refused "terms differ")))
      (1 (dk:test-result $mode True))
      ($failure $failure))))

; Rewrite contexts are numbered in reverse order of first free occurrence on
; the left, as in Dedukti's scoper. A real binder shadows any pattern variable.
; Type annotations in that order see only the earlier pattern variables.
(= (dk:rule-plans $rules)
   (if (== $rules ()) ()
     (let* ((($r $rs) (decons-atom $rules)) ($h (dk:rule-plan $r)) ($t (dk:rule-plans $rs)))
       (cons-atom $h $t))))
(= (dk:rule-plan $rule)
   (case $rule
     (((DkRuleAnon $context $pattern $rhs)
       (let* (($decls (dk:context $context)) (($pat $next) (dk:number-jokers (dk:pattern $pattern) 1))
              ($names (dk:pat-order $pat $decls () ()))
              ($scope (dk:pv-scope $names 0)) ($hints (dk:hints $scope))
              ($n (size-atom $scope)) ($lhs (dk:pat-plan $pat $scope)) ($right (dk:term $rhs $scope))
              ($rhs-hints (cons-atom $right $hints)) ($terms (cons-atom $lhs $rhs-hints))
              ($ports (cons-atom (dk:val $n) $terms)))
         (if (dk:fresh-collision $pat $decls) (dk:unsupported "collision between declared and synthesized variable")
             (dk:op declare STAGE $ports))))
      ($other (dk:unsupported "named rewrite rule")))))

; What the context of a rule declares.
(= (dk:context $context) (case $context (((DkContextNone) ()) ((DkContextSome $decls) $decls))))

(= (dk:pattern $tree)
   (case $tree
     (((DkTopHead $name $args) (dk:pat-apps (dk:pattern $name) $args))
      ((DkTopParens $p $args) (dk:pat-apps (dk:pattern $p) $args))
      ((DkPatName $name) (dk:pattern $name))
      ((DkNameId $name)
       (let $text (dk:id $name) (if (== $text "_") dk:joker (dk:name $text))))
      ((DkNameQid $qualified) (dk:qualified-pattern $qualified))
      ((DkPatParens $p) (dk:pattern $p))
      ((DkPatApp $first $rest) (dk:pat-apps (dk:pattern $first) $rest))
      ((DkPatLambda $name $p) (dk:lambda (dk:id $name) (dk:pattern $p)))
      ($form (dk:unsupported "guarded rewrite pattern")))))
(= (dk:pat-apps $head $args)
   (if (== $args ()) $head
     (case $head
       ((dk:joker (dk:unsupported "applied anonymous rewrite variable"))
        ((dk:lambda $x $p) (dk:invalid "beta-redex in rewrite pattern"))
        ($fn (let ($a $rest) (decons-atom $args)
                 (dk:pat-apps (dk:ap $fn (dk:pattern $a)) $rest)))))))
(= (dk:find-hint $name $decls)
   (if (== $decls ()) dk:absent
     (let ($d $ds) (decons-atom $decls)
       (case $d
         (((DkContextBare $id) (if (== (dk:id $id) $name) dk:bare (dk:find-hint $name $ds)))
          ((DkContextTyped $id $type) (if (== (dk:id $id) $name) (dk:hint $type) (dk:find-hint $name $ds))))))))
(= (dk:member $x $xs)
   (if (== $xs ()) False (let ($h $t) (decons-atom $xs) (if (== $h $x) True (dk:member $x $t)))))
; Stock numbers anonymous occurrences from one in left-to-right order. Its
; names are observable: ?_1 on the right can cite the first such binding.
(= (dk:number-jokers $p $i)
   (case $p
     ((dk:joker (let* (($n (str:number->string $i)) ($name (str:concat "?_" $n)) ($j (+ $i 1)))
                   ((dk:fresh $name) $j)))
      ((dk:ap $f $a)
       (let* ((($l $j) (dk:number-jokers $f $i)) (($r $k) (dk:number-jokers $a $j))) ((dk:ap $l $r) $k)))
      ((dk:lambda $n $body)
       (let ($b $j) (dk:number-jokers $body $i) ((dk:lambda $n $b) $j)))
      ($other ($other $i)))))
(= (dk:fresh-collision $p $decls)
   (case $p
     (((dk:fresh $n) (not (== (dk:find-hint $n $decls) dk:absent)))
      ((dk:ap $f $a) (or (dk:fresh-collision $f $decls) (dk:fresh-collision $a $decls)))
      ((dk:lambda $n $body) (dk:fresh-collision $body $decls))
      ($other False))))
(= (dk:bound-before $n $bindings)
   (if (== $bindings ()) False (let ((dk:binding $name $hint) $rest) (decons-atom $bindings)
     (if (== $name $n) True (dk:bound-before $n $rest)))))
(= (dk:pat-order $p $ds $bound $seen)
   (case $p
     (((dk:name $n) (let $hint (dk:find-hint $n $ds)
                      (if (or (== $hint dk:absent) (or (dk:member $n $bound) (dk:bound-before $n $seen))) $seen
                          (cons-atom (dk:binding $n $hint) $seen))))
      ((dk:fresh $name) (cons-atom (dk:binding $name dk:bare) $seen))
      ((dk:ap $f $a) (dk:pat-order $a $ds $bound (dk:pat-order $f $ds $bound $seen)))
      ((dk:lambda $n $body) (dk:pat-order $body $ds (cons-atom $n $bound) $seen))
      ($other $seen))))
(= (dk:pv-scope $bindings $i)
   (if (== $bindings ()) ()
     (let* ((((dk:binding $name $hint) $t) (decons-atom $bindings)) ($rest (dk:pv-scope $t (+ $i 1))))
       (cons-atom (dk:pv $name $i $hint) $rest))))
(= (dk:hints $scope)
   (if (== $scope ()) ()
     (let* ((((dk:pv $n $i $annotation) $t) (decons-atom $scope))
            ($hint (case $annotation (((dk:hint $ty) (dk:term $ty $t)) ($bare (dk:val "-")))))
            ($tail (dk:hints $t)))
       (cons-atom $hint $tail))))
(= (dk:pat-plan $p $scope)
   (case $p
     (((dk:name $n) (dk:name-plan $n $scope 0))
      ((dk:fresh $name) (dk:name-plan $name $scope 0))
      ((dk:qualified-pattern $q) (dk:term (DkSQid $q) ()))
      ((dk:ap $fn $a) (dk:op build AP ((dk:pat-plan $fn $scope) (dk:pat-plan $a $scope))))
      ((dk:lambda $n $body) (dk:op build ULAM ((dk:pat-plan $body (cons-atom $n $scope)))))
      ($other $other))))

; A file opens its own named module. Further text can extend it using the
; returned session. Only receiver-installed imports are visible to REQUIRE.
(= (dk:last-part $parts)
   (let ($head $tail) (decons-atom $parts) (if (== $tail ()) $head (dk:last-part $tail))))
(= (dk:load-file $parser $path)
   (let* (($base (dk:last-part (str:split "/" $path))) ($n (str:byte-length $base)))
     (if (and (> $n 3) (str:ends-with $base ".dk"))
       (let* (($name (str:byte-slice $base 0 (- $n 3))) ($s (dk:tcalc)))
         (case $s
          (((tcalc:refused $why) $s) ((tcalc:unavailable $why) $s) ((tcalc:incomplete $why) $s)
           ($live (case (tcalc:declare $live MODULE_NAME ($name))
           ((True (case (dk:read-file $s $parser $path)
                    (((dk:checked $last) (dk:module $s $last)) ($stop $stop))))
            ($stop $stop)))))))
       (tcalc:refused "Dedukti module file name"))))
