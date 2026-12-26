; Checks Dedukti files by a compiled definition of Dedukti's logic.
;
;   (dk-session:check PROGRAM FILE)
;   (dk-session:check-by TEXT SOURCE)   the same with the text of the program, and with (File PATH) or
;                                       (Text MODULE TEXT)
;
; PROGRAM is the file with the compiled definition, a program of the calculus. The reader dk_source
; gives the entries of FILE, and they are put to a session of the calculus with this program one after
; the other. What the file declares is told to the session once the question about it is answered: a
; constant when its type has a sort, a definition when its value has the type, and the rewrite rules
; of one entry when each of them keeps types. What a file says of symbols that are associative and
; commutative is told by dk_sums, which is loaded with the first of them. A module that the file
; requires, or a name of which it uses, is read first, from the folder of the file or from one of
; &dk-session:folders.
;
; The answer is (Checked VERDICT (asked N)) with the number of the questions. The verdict is
;   (Accepted N)            all N entries of the file are right
;   (Refused MODULE I WHY)  the entry I of this module, counted from zero, is wrong. WHY is
;                           (NotAdmitted WHAT), where the question about WHAT is refused: (TypeOf NAME),
;                           (ValueOf NAME), (UnitOf NAME) or what a text says. Or it says what the reader
;                           has found
;   (Undecided MODULE I (NoProof WHAT END))   the search for WHAT ended without a proof, and it does not
;                           show that there is none
;   (Limit MODULE I NAME)   a question met a limit: budget, with which a larger budget may help, or
;                           memory, depth or size
;   (NotRead MODULE I WHAT) the file uses something that is not read here, or that is not there
;   (NoProgram WHY)         PROGRAM is no program
;   (NoFile FILE WHY)       FILE cannot be read, or it has not the name of a module
; Only the first two of them say something about the file.
!(import! &self "checker_session.metta")
!(import! &self "dk_source.metta")
!(bind! &dk-session:parser (new-state none))
!(bind! &dk-session:folders (new-state ()))
!(bind! &dk-session:rules (new-state 0))
!(bind! &dk-session:sums (new-state ()))    ; the symbols that are associative and commutative, see dk_sums
; (Constant MODULE NAME public) or (Constant MODULE NAME private), and the modules, (Module NAME read) or
; (Module NAME begun).
!(bind! &dk-session:constants (new-space))
!(bind! &dk-session:modules (new-space))

(= (dk-session:check $program $file)
   (let $definition (checker:definition $program) (dk-session:check-by $definition (File $file))))
(= (dk-session:check-by $definition $source)
   (let* (($_begun (checker:begin)) ($_rules (change-state! &dk-session:rules 0))
          ($_sums (change-state! &dk-session:sums ()))
          ($_constants (checker:empty &dk-session:constants (Constant $_m $_c $_k)))
          ($_modules (checker:empty &dk-session:modules (Module $_n $_state)))
          ($open (checker:open $definition (dk-session:assumed)))
          ($verdict (if (== $open true) (dk-session:source $source) $open)))
     (checker:checked $verdict ())))
; A told rewrite rule can assume these judgments, and no inference of the definition does.
(= (dk-session:assumed)
   ("(family head head)" "(family inside inside)" "(family same same)" "(family without without)"
    "(family outside outside)" "(family flat flat)" "(family onto onto)" "(family among among)"
    "(family taken taken)" "(family minus minus)" "(family equal equal)" "(family some some)" "(family fits fits)"))
(= (dk-session:source-parser)
   (case (get-state &dk-session:parser)
     ((none (let* (($parser (dk:source-parser)) ($_kept (change-state! &dk-session:parser $parser))) $parser))
      ($parser $parser))))

; A file has the name of its module. Its entries are read one after the other.
(= (dk-session:source $source)
   (case $source
     (((File $file) (dk-session:read-file $file)) ((Text $module $text) (dk-session:read-text $module "" $text)))))
(= (dk-session:read-file $file)
   (let* (($base (dk:last-part (str:split "/" $file))) ($n (str:byte-length $base)))
     (if (str:ends-with $base ".dk")
         (let* (($module (str:byte-slice $base 0 (- $n 3))) ($before (- (str:byte-length $file) $n))
                ($folder (str:byte-slice $file 0 $before)))
           (case (fs:read-text $file)
             (((Error $_call $why) (NoFile $file $why)) ($text (dk-session:read-text $module $folder $text)))))
         (NoFile $file "the name of a file ends with .dk"))))
(= (dk-session:read-text $module $folder $text)
   (let* (($_begun (add-atom &dk-session:modules (Module $module begun))) ($parser (dk-session:source-parser))
          ($verdict (case (dk:text-lines $parser $text)
                      (((DkFileLines $lines) (dk-session:lines $module $folder $lines 0))
                       ($why (checker:verdict ($module 0) (dk-session:no-entries $text $why))))))
          ($_not-begun (remove-atom &dk-session:modules (Module $module begun)))
          ($_read (add-atom &dk-session:modules (Module $module read))))
     $verdict))
; Why a text has no entries: it is none of Dedukti's, or the parser has not decided it.
(= (dk-session:no-entries $text $why)
   (case $why
     (((dk:parse-failed (At $byte $what)) (let ($n $column) (checker:place $text 1 $byte) (NoParse $n $column $what)))
      ((dk:parse-failed $answer) (checker:parsed $answer $text 1))
      ($_ (NotRead $why)))))
; An entry that uses a name of a module that is not read is begun again when the module is read. Nothing
; has been told before.
(= (dk-session:lines $module $folder $lines $i)
   (case $lines
     ((() (Accepted $i))
      ((cons $line $more)
       (let* (($_right (checker:begin-entry)) ($said (dk-session:line $module $folder $line)) ($wrong (checker:wrong)))
         (case ($wrong $said)
           (((none true) (dk-session:lines $module $folder $more (+ $i 1)))
            ((none (Ended $verdict)) $verdict)
            ((none $why) (checker:verdict ($module $i) $why))
            (((Unread $other) $_said)
             (case (dk-session:need $module $folder $other)
               ((true (dk-session:lines $module $folder $lines $i)) ((Ended $verdict) $verdict)
                ($why (checker:verdict ($module $i) $why)))))
            ($_ (checker:verdict ($module $i) $wrong)))))))))

; ---- The entries of a file.
(= (dk-session:line $m $folder $line)
   (case $line
     (((DkLineDecl $id $ps $a) (dk-session:constant $m $id $ps $a public (injective)))
      ((DkLineDeclPrv $id $ps $a) (dk-session:constant $m $id $ps $a private (definable)))
      ((DkLineDeclInj $id $ps $a) (dk-session:constant $m $id $ps $a public (injective definable)))
      ((DkLineDeclPrvInj $id $ps $a) (dk-session:constant $m $id $ps $a private (injective definable)))
      ((DkLineDeclDef $id $ps $a) (dk-session:constant $m $id $ps $a public (definable)))
      ((DkLineDefAc $id $a) (dk-session:sum $m $id $a nothing public))
      ((DkLinePrvDefAc $id $a) (dk-session:sum $m $id $a nothing private))
      ((DkLineDefAcu $id $a $u) (dk-session:sum $m $id $a $u public))
      ((DkLinePrvDefAcu $id $a $u) (dk-session:sum $m $id $a $u private))
      ((DkLineDef $id $ps $a $t) (dk-session:definition $m $id $ps $a $t def))
      ((DkLineThm $id $ps $a $t) (dk-session:definition $m $id $ps $a $t thm))
      ((DkLineRules $rules) (dk-session:rules $m $rules ()))
      ((DkLineInfer $t) (dk-session:typed $m $t))
      ((DkLineInferCfg $c $t) (dk-session:configured $c (dk-session:typed $m $t)))
      ((DkLineEval $t) (dk-session:typed $m $t))
      ((DkLineEvalCfg $c $t) (dk-session:configured $c (dk-session:typed $m $t)))
      ((DkLineCheck $word $t $a)
       (let* (($u (dk-session:term $m $t () 0)) ($b (dk-session:term $m $a () 0)))
         (case (checker:ask-about "a type" (sorted $b))
           (((Yes ($c $_s)) (dk-session:command $word (checks $u (of t $c)))) ($stop $stop)))))
      ((DkLineConvert $word $l $r)
       (let* (($u (dk-session:term $m $l () 0)) ($v (dk-session:term $m $r () 0)))
         (case (checker:ask-about "the left side" (type $u))
           (((Yes ($a $_t))
             (case (checker:ask-about "the right side" (type $v))
               (((Yes ($b $_u)) (dk-session:command $word (same (of t $a) (of t $b)))) ($stop $stop))))
            ($stop $stop)))))
      ((DkLineRequire $_word $id) (dk-session:need $m $folder (dk-session:unquoted (dk:id $id))))
      ((DkLineName $_n) true) ((DkLinePrint $_t) true) ((DkLineGdt $_n) true))))
(= (dk-session:typed $m $t)
   (let* (($u (dk-session:term $m $t () 0)) ($answer (checker:ask-about "a term" (type $u))))
     (case $answer (((Yes $_parts) true) ($stop $stop)))))
; The options of a command say how far a term is computed, which decides nothing. Each kind can stand
; there once: a form, a strategy, a number of steps.
(= (dk-session:configured (DkConfigIds $ids) $answer)
   (let $kinds (dk-session:kinds $ids)
     (if (dk-session:distinct-kinds $kinds) $answer (checker:is-wrong "the options of a command"))))
(= (dk-session:kinds $ids)
   (case $ids
     ((() ())
      ((cons $id $more)
       (let* (($kind (dk-session:kind (dk:id $id))) ($rest (dk-session:kinds $more))) (cons $kind $rest))))))
(= (dk-session:kind $x)
   (case $x
     (("SNF" form) ("WHNF" form) ("CBN" strategy) ("CBV" strategy) ("CBSV" strategy)
      ($_ (if (== (str:trim-chars "0123456789" "both" $x) "") steps none)))))
(= (dk-session:distinct-kinds $kinds)
   (case $kinds
     ((() true)
      ((cons $k $more) (and (not (or (== $k none) (is-member $k $more))) (dk-session:distinct-kinds $more))))))
; An assertion has to hold, or not to hold, and it does not hold only if the question is refused. A check
; claims nothing.
(= (dk-session:command $word $question)
   (let $answer (checker:ask-about "an assertion" $question)
     (case ($word $answer)
       ((((DkAssertNot) (Yes $_parts)) (NotAdmitted "the negation of an assertion"))
        (((DkAssertNot) (NotAdmitted $_what)) true)
        (($_ (Yes $_parts)) true)
        (((DkCheck) (NotAdmitted $_what)) true) (((DkCheck) (NoProof $_what $_end)) true)
        (((DkCheckNot) (NotAdmitted $_what)) true) (((DkCheckNot) (NoProof $_what $_end)) true)
        ($_ $answer)))))
; A module is read once. One that is begun waits for the module HERE, so HERE cannot wait for it.
(= (dk-session:need $here $folder $module)
   (case (dk-session:state $module)
     ((read true)
      (begun (if (== $here $module) true (Circle $module)))
      ($_ (let* (($folders (get-state &dk-session:folders))
                 ($file (dk-session:find (str:concat $module ".dk") (cons $folder $folders))))
            (if (== $file none) (NotRead (NoFile $module))
                (case (dk-session:read-file $file)
                  (((Accepted $_n) (if (== (dk-session:state $module) read) true (NotRead (NoFile $module))))
                   ($verdict (Ended $verdict))))))))))
(= (dk-session:state $module)
   (case (collapse (match &dk-session:modules (Module $module $state) $state))
     ((() none) ((cons $state $_more) $state))))
(= (dk-session:find $name $folders)
   (case $folders
     ((() none)
      ((cons $folder $more)
       (let $file (str:concat $folder $name) (if (fs:exists $file) $file (dk-session:find $name $more)))))))

(= (dk-session:constant $m $id $ps $a $kind $says)
   (let* (($name (dk:id $id)) ($_new (dk-session:unless-new $m $name)) ($b (dk-session:params $m "Pi" $ps $a () 0)))
     (case (checker:ask-about (TypeOf $name) (sorted $b))
       (((Yes ($c $_s)) (dk-session:declare $m $name $kind $c $says ()))
        ($stop $stop)))))
(= (dk-session:sum $m $id $t $unit $kind)
   (let $_loaded (import! &self (library dk_sums)) (dk-sums:declare $m $id $t $unit $kind)))
(= (dk-session:definition $m $id $ps $type $t $word)
   (let* (($name (dk:id $id)) ($_new (dk-session:unless-new $m $name)) ($v (dk-session:params $m "Lam" $ps $t () 0)))
     (case $type
       (((DkType $a)
         (let $b (dk-session:params $m "Pi" $ps $a () 0)
           (case (checker:ask-about (TypeOf $name) (sorted $b))
             (((Yes ($c $_s))
               (case (checker:ask-about (ValueOf $name) (checks $v (of t $c)))
                 (((Yes ($u)) (dk-session:defined $m $name $word $c $u)) ($stop $stop))))
              ($stop $stop)))))
        ((DkNoType)
         (case (checker:ask-about (ValueOf $name) (type $v))
           (((Yes ($u $b))
             (case (checker:ask-about (TypeOf $name) (sorted (of t $b)))
               (((Yes ($c $_s)) (dk-session:defined $m $name $word $c $u)) ($stop $stop))))
            ($stop $stop))))))))
; A theorem is a constant for later entries, its proof is not looked at again.
(= (dk-session:defined $m $name $word $type $value)
   (if (== $word thm) (dk-session:declare $m $name public $type (injective) ())
       (dk-session:declare $m $name public $type (definable) (fires $value))))
(= (dk-session:declare $m $name $kind $type $says $value)
   (let* (($c (dk-session:full $m $name)) ($claims (dk-session:claims $c $says))
          ($last (case $value ((($j $u) (cons ($j ($c) (of t $u)) $claims)) ($_ $claims))))
          ($all (cons (declared ($c) (of t $type)) $last))
          ($_noted (add-atom &dk-session:constants (Constant $m $name $kind))))
     (checker:extend (result-sort $c "Expr") $all)))
(= (dk-session:claims $c $says)
   (case $says ((() ()) ((cons $j $more) (let $rest (dk-session:claims $c $more) (cons ($j ($c)) $rest))))))
(= (dk-session:full $m $name) (str:join "." ($m $name)))
(= (dk-session:unless-new $m $name)
   (if (== () (collapse (match &dk-session:constants (Constant $m $name $k) $k))) true
       (checker:is-wrong (DeclaredTwice $name))))

; ---- Terms, with a name for each binder that says how many stand outside it. SCOPE has the pairs of
; the names in the file and here, the nearest binder first. (NotHere WHY) stands for a name that means
; something which this term cannot use.
(= (dk-session:local $letter $d) (str:string->symbol (str:concat $letter (str:number->string $d))))
(= (dk-session:binds $letter $d) (str:string->symbol (str:concat (str:concat $letter (str:number->string $d)) ".")))
(= (dk-session:term $m $t $scope $d)
   (case $t
     (((DkTermA $a) (dk-session:term $m $a $scope $d))
      ((DkSParen $a) (dk-session:term $m $a $scope $d))
      ((DkApp $f $args) (let $g (dk-session:term $m $f $scope $d) (dk-session:applied $m $g $args $scope $d)))
      ((DkSType) ("Sort" ("Type")))
      ((DkSId $id) (dk-session:named $m (dk:id $id) $scope))
      ((DkSQid $q) (dk-session:qualified $m $q))
      ((DkLam $x $b) (let $body (dk-session:below $m $x $b $scope $d) ("Fun" $body)))
      ((DkLamTyped $x $a $b) (dk-session:bound $m "Lam" (dk:id $x) $a $b $scope $d))
      ((DkPiNamed $x $a $b) (dk-session:bound $m "Pi" (dk:id $x) $a $b $scope $d))
      ((DkPiNamedParen $x $a $b) (dk-session:bound $m "Pi" (dk:id $x) $a $b $scope $d))
      ((DkArrow $a $b) (dk-session:bound $m "Pi" none $a $b $scope $d))
      ((DkLet $x $a $v $b)
       (let* (($f (dk-session:bound $m "Lam" (dk:id $x) $a $b $scope $d)) ($w (dk-session:term $m $v $scope $d)))
         ("App" $f $w)))
      ($_ (checker:is-wrong (NotRead "a term"))))))
(= (dk-session:applied $m $f $args $scope $d)
   (case $args
     ((() $f)
      ((cons $a $more)
       (let $b (dk-session:term $m $a $scope $d) (dk-session:applied $m ("App" $f $b) $more $scope $d))))))
(= (dk-session:below $m $x $b $scope $d)
   (let* (($name (dk-session:local "x" $d)) ($binder (dk-session:binds "x" $d)) ($id (dk:id $x))
          ($body (dk-session:term $m $b (cons ($id $name) $scope) (+ $d 1))))
     ($binder $body)))
(= (dk-session:bound $m $head $id $a $b $scope $d)
   (let* (($type (dk-session:term $m $a $scope $d))
          ($name (dk-session:local "x" $d)) ($binder (dk-session:binds "x" $d))
          ($body (dk-session:term $m $b (cons ($id $name) $scope) (+ $d 1))))
     ($head $type ($binder $body))))
(= (dk-session:params $m $head $ps $body $scope $d)
   (case $ps
     ((() (dk-session:term $m $body $scope $d))
      ((cons (DkParamDecl $x $a) $more)
       (let* (($type (dk-session:term $m $a $scope $d)) ($name (dk-session:local "x" $d)) ($id (dk:id $x))
              ($binder (dk-session:binds "x" $d))
              ($inside (dk-session:params $m $head $more $body (cons ($id $name) $scope) (+ $d 1))))
         ($head $type ($binder $inside)))))))
(= (dk-session:look $x $pairs)
   (case $pairs ((() none) ((cons ($y $v) $more) (if (== $x $y) $v (dk-session:look $x $more))))))
(= (dk-session:named $m $x $scope)
   (case (dk-session:look $x $scope)
     ((none (dk-session:known $m $m $x)) ((NotHere $why) (checker:is-wrong $why)) ($here $here))))
(= (dk-session:known $here $m $x)
   (case (collapse (match &dk-session:constants (Constant $m $x $k) $k))
     (((public) (let $c (dk-session:full $m $x) ($c)))
      ((private) (if (== $here $m) (let $c (dk-session:full $m $x) ($c)) (checker:is-wrong (Private $x))))
      ($_ (checker:is-wrong (Unknown $x))))))
(= (dk-session:qualified $here $q)
   (let* (($text (case $q (((DkQualPlain $t) $t) ((DkQualSid $t) $t) ((DkQualSidQ $t) $t) ((DkQualSidQSid $t) $t))))
          ($separator (if (str:starts-with $text "{|") "|}." ".")) ($at (str:find $text $separator))
          ($end (if (str:starts-with $text "{|") (+ $at 2) $at)) ($n (str:byte-length $text))
          ($module (dk-session:unquoted (str:byte-slice $text 0 $end))) ($name (str:byte-slice $text (+ $end 1) $n)))
     (case (if (== $here $module) read (dk-session:state $module))
       ((read (dk-session:known $here $module $name)) (begun (checker:is-wrong (Circle $module)))
        ($_ (checker:is-wrong (Unread $module)))))))
(= (dk-session:unquoted $name)
   (if (str:starts-with $name "{|") (str:byte-slice $name 2 (- (str:byte-length $name) 2)) $name))

; ---- Rewrite rules. A pattern is a name (named X), a constant of another module (global Q), an
; application (at P Q), a function (below X P) or a place (where T) that says what stands there.
(= (dk-session:shape $p)
   (case $p
     (((DkTopHead $f $args) (dk-session:shapes (dk-session:shape $f) $args))
      ((DkTopParens $f $args) (dk-session:shapes (dk-session:shape $f) $args))
      ((DkPatApp $f $args) (dk-session:shapes (dk-session:shape $f) $args))
      ((DkPatName $n) (dk-session:shape $n)) ((DkPatParens $q) (dk-session:shape $q))
      ((DkNameId $x) (let $id (dk:id $x) (named $id))) ((DkNameQid $q) (global $q))
      ((DkPatCondition $t) (where $t))
      ((DkPatLambda $x $q) (let* (($id (dk:id $x)) ($body (dk-session:shape $q))) (below $id $body))))))
(= (dk-session:shapes $f $args)
   (case $args ((() $f) ((cons $a $more) (let $b (dk-session:shape $a) (dk-session:shapes (at $f $b) $more))))))
(= (dk-session:shape-head $p) (case $p (((at $f $_a) (dk-session:shape-head $f)) ($_ $p))))
; What the pattern of a rule has used, in the order in which it stands there: the variables of the
; rule, the places without a name, and the places that say what stands there, (Place T NAMES) with the
; names that are bound around it.
!(bind! &dk-session:used (new-state ()))
!(bind! &dk-session:unnamed (new-state 0))
!(bind! &dk-session:places (new-state ()))
(= (dk-session:append! $state $x)
   (let* (($old (get-state $state)) ($new (append $old ($x)))) (change-state! $state $new)))

; The checked rules of an entry are told together.
(= (dk-session:rules $m $rules $lines)
   (case $rules
     ((() (dk-session:tell-lines $lines))
      ((cons $rule $more)
       (let* (((Rule $context $pattern $right) (dk-session:rule-parts $rule))
              ($question (dk-session:rule $m $context (dk-session:shape $pattern) $right)))
         (case (checker:ask-about "a rewrite rule" (keeps $question ("Nothing") ("Nothing")))
           (((Yes ($q))
             (let* (($checked (dk-session:shown $q () 0)) ($told (dk-session:told $checked))
                    ($all (append $lines $told)))
               (if (== (checker:wrong) none) (dk-session:rules $m $more $all) wrong)))
            ($stop $stop))))))))
(= (dk-session:rule-parts $rule)
   (case $rule (((DkRuleAnon $c $p $r) (let $declared (dk:context $c) (Rule $declared $p $r)))
                ((DkRuleNamed $_n $c $p $r) (let $declared (dk:context $c) (Rule $declared $p $r))))))
(= (dk-session:tell-lines $lines)
   (case $lines
     ((() true)
      ((cons $line $more)
       (let* (($n (get-state &dk-session:rules)) ($_next (change-state! &dk-session:rules (+ $n 1)))
              ($told (checker:given (rule $n) $line)))
         (if (== $told true) (dk-session:tell-lines $more) $told))))))

; The rule as the question asks it: its variables in the order in which the pattern has them, then
; the places without a name, and then those that say what stands there.
(= (dk-session:rule $m $context $p $right)
   (let* (($_used (change-state! &dk-session:used ())) ($_unnamed (change-state! &dk-session:unnamed 0))
          ($_places (change-state! &dk-session:places ()))
          ($names (dk-session:context-names $context)) ($_head (dk-session:rule-head $names $p))
          ($left (dk-session:pattern $m $names $p () 0))
          ($used (get-state &dk-session:used)) ($scope (dk-session:numbered "v" $used 0 ()))
          ($k (get-state &dk-session:unnamed)) ($places (get-state &dk-session:places))
          ($_all (if (or (== $places ()) (== (size-atom $used) (size-atom $names))) true
                     (checker:is-wrong "a variable of the rule does not stand on its left side")))
          ($all (dk-session:also-unnamed 0 $k $scope)) ($r (dk-session:term $m $right $all 0))
          ($inner (dk-session:guarded $m $places 0 $all ("Arrow" $left $r)))
          ($middle (dk-session:open-places $k $inner)))
     (dk-session:quantified $m $context $used 0 () $middle)))
(= (dk-session:context-names $context)
   (case $context
     ((() ())
      ((cons $c $more)
       (let* (($x (case $c (((DkContextBare $id) (dk:id $id)) ((DkContextTyped $id $_a) (dk:id $id)))))
              ($rest (dk-session:context-names $more)))
         (cons $x $rest))))))
(= (dk-session:context-type $x $context)
   (case $context
     ((() none)
      ((cons (DkContextTyped $id $a) $more) (if (== $x (dk:id $id)) (typed $a) (dk-session:context-type $x $more)))
      ((cons $_c $more) (dk-session:context-type $x $more)))))
(= (dk-session:rule-head $names $p)
   (case (dk-session:shape-head $p)
     (((global $_q) true)
      ((named $x)
       (if (or (== $x "_") (is-member $x $names))
           (checker:is-wrong "a rule for something else than a constant") true))
      ($_ (dk-session:no-name)))))
(= (dk-session:no-name) (checker:is-wrong "a pattern begins with something else than a name"))
(= (dk-session:numbered $letter $names $i $scope)
   (case $names
     ((() $scope)
      ((cons $x $more)
       (let $v (dk-session:local $letter $i) (dk-session:numbered $letter $more (+ $i 1) (cons ($x $v) $scope)))))))
; The right side can cite a place without a name, as ?_1 for the first one. So can a place {t}.
(= (dk-session:also-unnamed $i $k $scope)
   (if (== $i $k) $scope
       (let* (($x (dk-session:unnamed-name $i)) ($v (dk-session:local "j" $i)))
         (dk-session:also-unnamed (+ $i 1) $k (cons ($x $v) $scope)))))
(= (dk-session:unnamed-name $i) (str:concat "?_" (str:number->string (+ $i 1))))
(= (dk-session:pattern $m $names $p $scope $d)
   (case $p
     (((at $f $a)
       (let* (($_name (case $f (((below $_x $_q) (dk-session:no-name)) ((where $_t) (dk-session:no-name)) ($_ true))))
              ($g (dk-session:pattern $m $names $f $scope $d)) ($b (dk-session:pattern $m $names $a $scope $d)))
         ("App" $g $b)))
      ((below $x $q)
       (let* (($name (dk-session:local "x" $d)) ($binder (dk-session:binds "x" $d))
              ($body (dk-session:pattern $m $names $q (cons ($x $name) $scope) (+ $d 1))))
         ("Fun" ($binder $body))))
      ((where $t)
       (let* (($i (size-atom (get-state &dk-session:places)))
              ($_kept (dk-session:append! &dk-session:places (Place $t $scope))))
         (dk-session:local "z" $i)))
      ((global $q) (dk-session:qualified $m $q))
      ((named "_")
       (let* (($i (get-state &dk-session:unnamed)) ($_next (change-state! &dk-session:unnamed (+ $i 1)))
              ($x (dk-session:unnamed-name $i))
              ($_other (if (and (== (dk-session:look $x $scope) none) (not (is-member $x $names))) true
                           (checker:is-wrong (NotRead "a variable with the name of a place without one")))))
         (dk-session:local "j" $i)))
      ((named $x)
       (let $here (dk-session:look $x $scope)
         (if (not (== $here none)) $here
             (if (is-member $x $names) (dk-session:variable $x) (dk-session:known $m $m $x))))))))
(= (dk-session:variable $x)
   (let* (($used (get-state &dk-session:used)) ($i (dk-session:position $x $used 0)))
     (if (== $i none)
         (let* (($n (size-atom $used)) ($_kept (dk-session:append! &dk-session:used $x))) (dk-session:local "v" $n))
         (dk-session:local "v" $i))))
(= (dk-session:position $x $list $i)
   (case $list ((() none) ((cons $y $more) (if (== $x $y) $i (dk-session:position $x $more (+ $i 1)))))))
; What a place says is said for all values of the variables that are bound around it.
(= (dk-session:guarded $m $places $i $scope $rule)
   (case $places
     ((() $rule)
      ((cons (Place $t $around) $more)
       (let* (($here (dk-session:hidden $around "a place {t} that mentions a variable bound around it" $scope))
              ($u (dk-session:term $m $t $here 0)) ($_typed (dk-session:has-types $u))
              ($binder (dk-session:binds "z" $i))
              ($inside (dk-session:guarded $m $more (+ $i 1) $scope $rule)))
         ("Guarded" $u ($binder $inside)))))))
(= (dk-session:hidden $names $why $scope)
   (case $names
     ((() $scope)
      ((cons ($x $_v) $more) (let $rest (dk-session:hidden $more $why $scope) (cons ($x (NotHere $why)) $rest))))))
; Nobody finds the types that a place leaves out.
(= (dk-session:has-types $t)
   (case $t
     ((("Fun" $_f) (checker:is-wrong (NotRead "a function without a type in a place {t}")))
      ((cons $first $more) (let $_first (dk-session:has-types $first) (dk-session:has-types $more)))
      ($_ true))))
(= (dk-session:open-places $k $rule)
   (if (== $k 0) $rule
       (let $binder (dk-session:binds "j" (- $k 1)) (dk-session:open-places (- $k 1) ("Variable" ($binder $rule))))))
; A type that the file gives to a variable can mention those that stand before it in the pattern. If it
; mentions a place without a name, that is not read here.
(= (dk-session:quantified $m $context $used $i $scope $rule)
   (case $used
     ((() $rule)
      ((cons $x $more)
       (let* (($v (dk-session:local "v" $i)) ($binder (dk-session:binds "v" $i))
              ($inside (dk-session:quantified $m $context $more (+ $i 1) (cons ($x $v) $scope) $rule)))
         (case (dk-session:context-type $x $context)
           (((typed $a)
             (let* (($unnamed (dk-session:also-unnamed 0 (get-state &dk-session:unnamed) ()))
                    ($here (dk-session:hidden $unnamed (NotRead "a type that mentions a place without a name") $scope))
                    ($b (dk-session:term $m $a $here 0)))
               ("Annotated" $b ($binder $inside))))
            ($_ ("Variable" ($binder $inside))))))))))

; An entry of the table t as a term, with a name for each binder as above.
(= (dk-session:shown $n $scope $d)
   (let $e (checker:entry $n)
     (case $e
       (((cons app (cons "@tuple" $parts)) (dk-session:shown-parts $parts $scope $d))
        ((lam $b)
         (let* (($name (dk-session:local "x" $d)) ($binder (dk-session:binds "x" $d))
                ($body (dk-session:shown $b (cons $name $scope) (+ $d 1))))
           ($binder $body)))
        ((bound $i) (index-atom $scope $i))
        ($_ $e)))))
(= (dk-session:shown-parts $parts $scope $d)
   (case $parts
     ((() ())
      ((cons $n $more)
       (let* (($first (dk-session:shown $n $scope $d)) ($rest (dk-session:shown-parts $more $scope $d)))
         (cons $first $rest))))))

; ---- What a checked rule tells: fires(l, r) for all values of its unknowns, if the arguments compute
; to what the pattern has there. An argument of the head is one unknown. Where the pattern has a
; constructor, a premise computes it: head, or inside for an argument below binders, which is then a
; function of the variables that are bound there. A variable of the rule is what stands at its first
; place; at a second one, and at a place that says what stands there, the last premises ask whether it
; is the same.
!(bind! &dk-session:unknowns (new-state ()))      ; the bindings, (binding @K SORT)
!(bind! &dk-session:premises (new-state ()))
!(bind! &dk-session:conditions (new-state ()))    ; (Same UNKNOWN T) for a place, or a judgment
!(bind! &dk-session:variables (new-state ()))     ; the names of the rule's variables
!(bind! &dk-session:given-places (new-state ()))  ; (NAME T)
!(bind! &dk-session:found (new-state ()))         ; (NAME (UNKNOWN ARGUMENTS ENV))
(= (dk-session:told $rule)
   (let* (($_1 (change-state! &dk-session:variables ())) ($_2 (change-state! &dk-session:given-places ()))
          ((Arrow $left $right) (dk-session:opened $rule 0)))
     (if (== (get-state &dk-session:sums) ())
         (let* (($_new (dk-session:new-line)) ($l (dk-session:form $left ())) ($line (dk-session:line-for $l $right)))
           ($line))
         (dk-sums:told $left $right))))
(= (dk-session:new-line)
   (let* (($_1 (change-state! &dk-session:unknowns ())) ($_2 (change-state! &dk-session:premises ()))
          ($_3 (change-state! &dk-session:conditions ())))
     (change-state! &dk-session:found ())))
(= (dk-session:line-for $l $right)
   (let* (($r (dk-session:value $right ())) ($asked (dk-session:conditions (get-state &dk-session:conditions)))
          ($bindings (get-state &dk-session:unknowns)) ($premises (append (get-state &dk-session:premises) $asked))
          ($hypotheses (dk-session:hypotheses $premises)) ($context (cons context (append $bindings $hypotheses))))
     (sequent $context (fires $l $r))))
(= (dk-session:opened $rule $d)
   (case $rule
     ((("Variable" ($_b $more))
       (let* (($v (dk-session:local "x" $d)) ($_kept (dk-session:append! &dk-session:variables $v)))
         (dk-session:opened $more (+ $d 1))))
      (("Guarded" $t ($_b $more))
       (let* (($v (dk-session:local "x" $d)) ($_kept (dk-session:append! &dk-session:given-places ($v $t))))
         (dk-session:opened $more (+ $d 1))))
      (("Arrow" $l $r) (Arrow $l $r)))))
(= (dk-session:hypotheses $judgments)
   (case $judgments ((() ()) ((cons $j $more) (let $rest (dk-session:hypotheses $more) (cons (given $j) $rest))))))
(= (dk-session:spine $t $args) (case $t ((("App" $f $a) (dk-session:spine $f (cons $a $args))) ($_ ($t $args)))))
(= (dk-session:apply-to $f $args) (case $args ((() $f) ((cons $a $more) (dk-session:apply-to ("App" $f $a) $more)))))
; A new unknown, a function of so many arguments, and an unknown at its arguments.
(= (dk-session:unknown $arity)
   (let* (($n (size-atom (get-state &dk-session:unknowns)))
          ($u (dk-session:local "@" $n)) ($sort (dk-session:sort $arity))
          ($_kept (dk-session:append! &dk-session:unknowns (binding $u $sort))))
     $u))
(= (dk-session:sort $arity) (if (== $arity 0) "Expr" (let $more (dk-session:sort (- $arity 1)) (Arrow "Expr" $more))))
(= (dk-session:at $u $args) (if (== $args ()) $u (cons @apply (cons $u $args))))
; ENV has the binders around a place, the outermost first: (NAME UNKNOWN), where the unknown at the
; names before it is the type of the variable.
(= (dk-session:names $env)
   (case $env ((() ()) ((cons ($x $_u) $more) (let $rest (dk-session:names $more) (cons $x $rest))))))
(= (dk-session:holes $ps $env)
   (case $ps
     ((() ())
      ((cons $p $more)
       (let* (($h (dk-session:hole $p $env)) ($rest (dk-session:holes $more $env))) (cons $h $rest))))))
(= (dk-session:hole $p $env)
   (let* ((($f $args) (dk-session:spine $p ())) ($place (dk-session:look $f (get-state &dk-session:given-places))))
     (if (not (== $place none))
         (let* (($u (dk-session:unknown 0)) ($_asked (dk-session:append! &dk-session:conditions (Same $u $place)))) $u)
         (if (is-member $f (get-state &dk-session:variables)) (dk-session:variable-place $f $args $env)
             (let* (($names (dk-session:names $env)) ($n (size-atom $names)) ($u (dk-session:unknown $n))
                    ($e (dk-session:at $u $names)) ($before (get-state &dk-session:premises))
                    ($_empty (change-state! &dk-session:premises ())) ($form (dk-session:form $p $env))
                    ($inner (get-state &dk-session:premises)) ($premise (dk-session:computed $e $form $env $n))
                    ($all (append $before (cons $premise $inner))) ($_all (change-state! &dk-session:premises $all)))
               $e)))))
(= (dk-session:variable-place $f $args $env)
   (let* (($names (dk-session:names $env)) ($_distinct (dk-session:distinct $args $names)) ($n (size-atom $args))
          ($u (dk-session:unknown $n)) ($e (dk-session:at $u $args))
          ($old (dk-session:look $f (get-state &dk-session:found)))
          ($_said (case $old
                    ((none (dk-session:append! &dk-session:found ($f ($u $args $env))))
                     (($v $others $_env)
                      (if (== (size-atom $others) $n)
                          (let* (($o (dk-session:at $v $args)) ($pairs (dk-session:pairs $names $names))
                                 ($a (dk-session:function $names $env $pairs () $e))
                                 ($b (dk-session:function $names $env $pairs () $o)))
                            (dk-session:append! &dk-session:conditions (same $a $b)))
                          (checker:is-wrong "a variable of a pattern with different numbers of arguments")))))))
     (if (== (size-atom $names) $n) $e
         (let* (($m (size-atom $names)) ($whole (dk-session:unknown $m)) ($left (dk-session:not-among $names $args))
                ($_gone (dk-session:leave-out $whole $names $left $u $args)))
           (dk-session:at $whole $names)))))
; What stands at this place may mention all variables that are bound around it. The ones that the
; pattern leaves out go one after the other: a premise computes the place until this one is gone.
(= (dk-session:leave-out $place $around $left $u $args)
   (case $left
     ((() true)
      ((cons $y $more)
       (let* (($rest (dk-session:not-among $around ($y))) ($last (== $more ()))
              ($result (if $last $u (let $n (size-atom $rest) (dk-session:unknown $n)))) ($given (if $last $args $rest))
              ($a (dk-session:at $place $around)) ($b (dk-session:at $result $given))
              ($_asked (dk-session:append! &dk-session:premises (dk-session:gone $y $rest $a $b))))
         (dk-session:leave-out $result $rest $more $u $args))))))
; It has to hold for all values of the others. So it is said of the functions of them, whose types
; nobody looks at.
(= (dk-session:gone $y $rest $a $b)
   (let* (($binder (dk-session:binder $y)) ($f (dk-session:functions $rest $a)) ($g (dk-session:functions $rest $b)))
     (if (== $rest ()) (without ($binder $f) $g) (outside ($binder $f) $g))))
(= (dk-session:functions $names $t)
   (case $names
     ((() $t)
      ((cons $x $more)
       (let* (($binder (dk-session:binder $x)) ($body (dk-session:functions $more $t)))
         ("Lam" ("Sort" ("Type")) ($binder $body)))))))
(= (dk-session:binder $x) (let $text (str:concat $x "") (str:string->symbol (str:concat $text "."))))
(= (dk-session:not-among $names $others)
   (case $names
     ((() ())
      ((cons $x $more)
       (let $rest (dk-session:not-among $more $others) (if (is-member $x $others) $rest (cons $x $rest)))))))
(= (dk-session:distinct $args $names)
   (case $args
     ((() true)
      ((cons $a $more)
       (if (and (is-member $a $names) (not (is-member $a $more))) (dk-session:distinct $more $names)
           (checker:is-wrong "a variable of a pattern applied to something else than different bound variables"))))))
; The pattern as the argument has to be, once it is computed.
(= (dk-session:form $p $env)
   (case $p
     ((("Lam" $_type ($binder $q))
       (let* (($names (dk-session:names $env)) ($n (size-atom $names))
              ($u (dk-session:unknown $n)) ($type (dk-session:at $u $names))
              ($x (dk-session:bound-name $binder)) ($body (dk-session:hole $q (append $env (($x $u))))))
         ("Lam" $type ($binder $body))))
      ((Sum $c $parts $more) (dk-sums:form $c $parts $more $env))
      ($_ (let* ((($f $args) (dk-session:spine $p ())) ($holes (dk-session:holes $args $env)))
            (dk-session:apply-to $f $holes))))))
(= (dk-session:bound-name $binder)
   (let $text (str:concat $binder "") (str:string->symbol (str:byte-slice $text 0 (- (str:byte-length $text) 1)))))
(= (dk-session:computed $e $form $env $n)
   (if (== $n 0) (head $e $form)
       (let* (($names (dk-session:names $env)) ($pairs (dk-session:pairs $names $names)) ($depth (dk-session:depth $n))
              ($a (dk-session:function $names $env $pairs () $e))
              ($b (dk-session:function $names $env $pairs () $form)))
         (inside $depth $a $b))))
(= (dk-session:depth $n) (if (== $n 0) ("Here") (let $k (dk-session:depth (- $n 1)) ("Below" $k))))
(= (dk-session:pairs $xs $ys)
   (case ($xs $ys)
     ((((cons $x $more) (cons $y $others)) (let $rest (dk-session:pairs $more $others) (cons ($x $y) $rest)))
      ($_ ()))))
; T as a function of these bound variables. PAIRS says what stands for the variables of the pattern, and
; OUTSIDE has the pairs of those that are bound already.
(= (dk-session:function $names $env $pairs $outside $t)
   (case $names
     ((() $t)
      ((cons $x $more)
       (let* (($type (dk-session:type-of $x $env $outside ())) ($y (dk-session:look $x $pairs))
              ($binder (dk-session:binder $y))
              ($inside (dk-session:function $more $env $pairs (cons ($x $y) $outside) $t)))
         ("Lam" $type ($binder $inside)))))))
; The type of a bound variable mentions those that are bound outside it, so each has to be there.
(= (dk-session:type-of $x $env $pairs $before)
   (case $env
     (((cons ($y $u) $more)
       (if (== $x $y) (dk-session:at $u $before)
           (let $v (dk-session:look $y $pairs)
             (if (== $v none)
                 (checker:is-wrong (NotRead "a function of a bound variable whose type mentions another one"))
                 (let $all (append $before ($v)) (dk-session:type-of $x $more $pairs $all)))))))))
; A term of the rule, with what the pattern has found for its variables. BOUND has the names that the
; term binds around this place: in a place {t} they can be the names of later places.
(= (dk-session:value $t $bound)
   (let* ((($f $args) (dk-session:spine $t ())) ($values (dk-session:values $args $bound)))
     (if (is-member $f $bound) (dk-session:apply-to $f $values)
         (if (is-member $f (get-state &dk-session:variables)) (dk-session:used $f $values)
             (if (== (dk-session:look $f (get-state &dk-session:given-places)) none)
                 (let $g (dk-session:inside-value $f $bound) (dk-session:apply-to $g $values))
                 (checker:is-wrong "a variable of the rule does not stand on its left side"))))))
(= (dk-session:inside-value $t $bound)
   (case $t
     ((("Lam" $a ($b $body)) (dk-session:value-below "Lam" $a $b $body $bound))
      (("Pi" $a ($b $body)) (dk-session:value-below "Pi" $a $b $body $bound))
      ($_ $t))))
(= (dk-session:value-below $head $a $b $body $bound)
   (let* (($c (dk-session:value $a $bound)) ($x (dk-session:bound-name $b))
          ($d (dk-session:value $body (cons $x $bound))))
     ($head $c ($b $d))))
(= (dk-session:values $ts $bound)
   (case $ts
     ((() ())
      ((cons $t $more)
       (let* (($v (dk-session:value $t $bound)) ($rest (dk-session:values $more $bound))) (cons $v $rest))))))
; With fewer arguments than at its place in the pattern a variable is a function of the others.
!(bind! &dk-session:others (new-state 0))
(= (dk-session:used $f $args)
   (case (dk-session:look $f (get-state &dk-session:found))
     ((none (checker:is-wrong "a variable of the rule does not stand on its left side"))
      (($u $names $env)
       (let* (($n (size-atom $names)) (($these $more) (dk-session:split $args $n ()))
              ($others (dk-session:new-names (- $n (size-atom $these)))) ($all (append $these $others))
              ($pairs (dk-session:pairs $names $all)) ($value (dk-session:at $u $all))
              ($left-out (dk-session:behind $names (size-atom $these))) ($outside (dk-session:pairs $names $these))
              ($function (dk-session:function $left-out $env $pairs $outside $value)))
         (dk-session:apply-to $function $more))))))
(= (dk-session:split $list $n $first)
   (if (== $n 0) ($first $list)
       (case $list
         ((() ($first ()))
          ((cons $x $more) (let $all (append $first ($x)) (dk-session:split $more (- $n 1) $all)))))))
(= (dk-session:behind $list $n) (if (== $n 0) $list (let (cons $_x $more) $list (dk-session:behind $more (- $n 1)))))
(= (dk-session:new-names $n)
   (if (== $n 0) ()
       (let* (($k (get-state &dk-session:others)) ($_next (change-state! &dk-session:others (+ $k 1)))
              ($y (dk-session:local "y" $k)) ($rest (dk-session:new-names (- $n 1))))
         (cons $y $rest))))
(= (dk-session:conditions $asked)
   (case $asked
     ((() ())
      ((cons (Same $u $t) $more)
       (let* (($v (dk-session:value $t ())) ($rest (dk-session:conditions $more))) (cons (same $u $v) $rest)))
      ((cons $j $more) (let $rest (dk-session:conditions $more) (cons $j $rest))))))
