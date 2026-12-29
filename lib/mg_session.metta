; Checks documents of Megalodon by a compiled definition of Megalodon's logic.
;
;   (mg-session:check PROGRAM FILE)
;   (mg-session:check-by TEXT SOURCE)   the same with the text of the program, and with (File FILE) or
;                                       (Lines LINES)
;
; PROGRAM is the file with the compiled definition, a program of the calculus. FILE is what
; `megalodon -sexprinfo` prints about a document, one record on each line. The reader mg_source gives the
; records, and they are put to a session of the calculus with this program one after the other. A constant
; is told to the session with its type, and with its value if it is defined. An axiom is told as a proof of
; what it says. So is a theorem, once the question is answered whether its proof shows it.
;
; A constant or a proposition has a name of its own, and the other records call it by its label. Megalodon
; makes the label from the normal form of what it stands for, so several names can have one label, each with
; other words. Then it is told once, and it is a question for the program whether a later record with this
; label says the same.
;
; The answer is (Checked VERDICT (asked N) (theorems T) (axioms NAMES) (admitted NAMES)). T theorems have a
; proof that was checked. NAMES are the axioms of the document, and the theorems that it states without a
; proof, unless the label was there before. The optional polymorphic mode also lists the parameters
; introduced by the document as (parameters ((NAME LABEL COUNT TYPE) ...)). The verdict is
;   (Accepted N)           all N records are right
;   (Refused LINE WHY)     the record on this line is wrong. WHY is (NotAdmitted (ProofOf NAME)), where the
;                          proof does not show the theorem, or (NotAdmitted (DeclaredTwice LABEL)), where this
;                          label had something else before, or (NotFormed WHY), where something is no term of
;                          the logic. Or it says what the reader has found
;   (Undecided LINE (NoProof WHAT END))   it was not found that the proof shows the theorem, and not that it
;                          does not. WHAT is (ProofOf NAME). The same with (DeclaredTwice LABEL)
;   (Limit LINE NAME)      a question met a limit: budget, with which a larger budget may help, or memory,
;                          depth or size
;   (NotRead LINE WHAT)    the record is not read here
;   (NoProgram WHY)        PROGRAM is no program for this logic
;   (NoFile FILE WHY)      FILE cannot be read
;   (NoAnswer LINE)        this file has no answer for the record
; Only the first two of them say something about the document.
!(import! &self "checker_session.metta")
!(import! &self "mg_source.metta")
!(bind! &mg-session:parser (new-state none))
!(bind! &mg-session:parameter-mode (new-state none))
!(bind! &mg-session:line (new-state 0))
!(bind! &mg-session:records (new-state 0))
!(bind! &mg-session:theorems (new-state 0))
; What is not at its end: (Theorem NAME LABEL COUNT FORMULA BEFORE) has no proof yet, where BEFORE is new, or true
; if the label is there and says the same. (Proved NAME) has one, and no MgQed yet. Otherwise it is none.
!(bind! &mg-session:open (new-state none))
; The number of the next entry of the table m.
!(bind! &mg-session:next (new-state 1))
; What was said: the names, (Name NAME), then (Constant LABEL COUNT TYPE), and of a definition (Value LABEL TERM)
; and (Height LABEL N), (Proposition LABEL COUNT), and what is not proved, (Axiom NAME) and (Admitted NAME).
; (Seen LABEL) stands there while the values of constants are looked through.
!(bind! &mg-session:said (new-space))

(= (mg-session:check $program $file)
   (let $definition (checker:definition $program) (mg-session:check-by $definition (File $file))))
(= (mg-session:check-by $definition $source)
   (let* (($_begun (mg-session:begin)) ($open (checker:open $definition ()))
          ($verdict (if (== $open true) (mg-session:document $source) $open)) ($t (get-state &mg-session:theorems))
          ($axioms (collapse (match &mg-session:said (Axiom $x) $x))) ($admitted (collapse (match &mg-session:said (Admitted $y) $y)))
          ($facts ((theorems $t) (axioms $axioms) (admitted $admitted))))
     (checker:checked $verdict
       (if (== (get-state &mg-session:parameter-mode) "polymorphic")
           (let $parameters (collapse (match &mg-session:said (Parameter $p) $p))
             (append $facts ((parameters $parameters))))
           $facts))))
(= (mg-session:begin)
   (let* (($_begun (checker:begin)) ($_line (change-state! &mg-session:line 0)) ($_records (change-state! &mg-session:records 0))
          ($_theorems (change-state! &mg-session:theorems 0)) ($_open (change-state! &mg-session:open none))
          ($_next (change-state! &mg-session:next 1)) ($_primitives (checker:empty &mg:primitives (Primitive $_n $_label)))
          ($_names (checker:empty &mg-session:said (Name $_name)))
          ($_constants (checker:empty &mg-session:said (Constant $_c $_i $_a)))
          ($_parameters (checker:empty &mg-session:said (Parameter $_p)))
          ($_values (checker:empty &mg-session:said (Value $_v $_t))) ($_heights (checker:empty &mg-session:said (Height $_d $_h)))
          ($_propositions (checker:empty &mg-session:said (Proposition $_p $_j))) ($_seen (checker:empty &mg-session:said (Seen $_s)))
          ($_axioms (checker:empty &mg-session:said (Axiom $_x))) ($_admitted (checker:empty &mg-session:said (Admitted $_y))))
     true))
(= (mg-session:is-said $what) (not (== (collapse (match &mg-session:said $what true)) ())))
(= (mg-session:source-parser)
   (case (get-state &mg-session:parser)
     ((none (let* (($parser (mg:source-parser)) ($_kept (change-state! &mg-session:parser $parser))) $parser))
      ($parser $parser))))

(= (mg-session:document $source)
   (case (mg-session:choice)
     ((true (let $parser (mg-session:source-parser)
              (case (checker:each-line $source (mg-session:line $parser))
                ((done (mg-session:whole)) ((Stopped $why) (mg-session:stopped $why))
                 (NoAnswer (let $line (get-state &mg-session:line) (NoAnswer $line))) ($verdict $verdict)))))
      ((Limited $name) (mg-session:stopped (Limited $name))) ($why (NoProgram $why)))))
; The choice operator belongs to the logic, and no record declares it. A program that does not take it is none
; for this logic.
(= (mg-session:choice)
   (let* (($predicate (MgFunctions (MgTypeVariable 0) (MgProp))) ($sort (mg:type (MgFunctions $predicate (MgTypeVariable 0)))))
     (mg-session:tell (mg:choice-name) 1 $sort () ())))
(= (mg-session:whole)
   (case (get-state &mg-session:open)
     ((none (let $n (get-state &mg-session:records) (Accepted $n)))
      ((Theorem $name $_label $_count $_formula $_before) (mg-session:stopped (WithoutProof $name)))
      ((Proved $name) (mg-session:stopped (WithoutQed $name))))))
(= (mg-session:stopped $why) (let $line (get-state &mg-session:line) (checker:verdict ($line) $why)))
(= (mg-session:line $parser $text)
   (let* (($line (+ (get-state &mg-session:line) 1)) ($_line (change-state! &mg-session:line $line)))
     (if (== (str:trim-chars " \t\r\n" "both" $text) "") true
         (let* (($_right (checker:begin-entry))
                ($said (case (mg:record $parser $text $line) (((Tree $record) (mg-session:record $record)) ($why $why))))
                ($wrong (checker:wrong)) ($n (+ (get-state &mg-session:records) 1)))
           (if (== $wrong none)
               (case $said ((true (let $_n (change-state! &mg-session:records $n) true))
                            (Notice true) ($why (Stopped $why))))
               (Stopped $wrong))))))

; ---- The records. Which definitions were opened for a proof (MgOpened) and which theorems it cites (MgCited)
; is said beside the proof, and is not looked at. MgQed stands directly behind the proof.
(= (mg-session:record $record)
   (case (get-state &mg-session:open)
     ((none (mg-session:statement $record))
      ((Proved $name)
       (case $record
         (((MgQed) (let $_closed (change-state! &mg-session:open none) true)) ($_ (checker:is-wrong (WithoutQed $name))))))
      ($theorem (mg-session:in-proof $theorem $record)))))
(= (mg-session:in-proof (Theorem $name $label $count $formula $before) $record)
   (case $record
     (((MgProof $name $proof) (mg-session:proof (Theorem $name $label $count $formula $before) $proof))
      ((MgOpened $_opened) true) ((MgCited $_cited) true)
      ; A successful search prints a salt of up to 64 hexadecimal digits.
      ; It leaves the proof obligation open, including at the end of a file.
      ((MgAdvice $line $column $salt)
       (if (and (and (> $line 0) (>= $column 0))
                (<= (str:byte-length $salt) (if (str:starts-with $salt "?t:") 68 66)))
           Notice (checker:is-wrong (WithoutProof $name))))
      ((MgAdmitted) (mg-session:admitted $name $label $count $formula $before))
      ((MgIncomplete) (mg-session:admitted $name $label $count $formula $before))
      ($_ (checker:is-wrong (WithoutProof $name))))))
(= (mg-session:statement $record)
   (case $record
     (((MgOpaqueWarning $_name) Notice)
      ((MgTransparentWarning $_name) Notice)
      ((MgPrimitive $n $name $label $type $_line)
       (if (== (mg-session:heading $name 0 0 $type) true)
           (let $_primitive (mg:primitive $n $label) (mg-session:constant $label 0 $type none)) wrong))
      ((MgParameter $name $label $count $type $_line)
       (mg-session:parameter $name $label $count $type))
      ((MgDefinition $name $label $count $type $value $_line)
       (if (== (mg-session:heading $name $count 6 $type) true) (mg-session:constant $label $count $type (value $value)) wrong))
      ((MgAxiom $name $label $count $formula $_line)
       (if (== (mg-session:heading $name $count 6 (MgProp)) true)
           (let $before (mg-session:before $label $count $formula)
             (mg-session:unproved (Axiom $name) $label $count $formula $before)) wrong))
      ((MgTheorem $name $label $_other $count $formula $_line)
       (if (== (mg-session:heading $name $count 6 (MgProp)) true)
           (let $before (mg-session:before $label $count $formula)
             (if (or (== $before new) (== $before true))
                 (let $_open (change-state! &mg-session:open (Theorem $name $label $count $formula $before)) true) $before)) wrong))
      ((MgOpened $_opened) true) ((MgCited $_cited) true)
      ($_ (checker:is-wrong WithoutTheorem)))))
; In the usual mode a parameter has no type variables. Mathdata can also
; supply a parameter at a type scheme. Use the same telescope as for
; definitions and report the first declaration of each parameter label.
(= (mg-session:parameter $name $label $count $type)
   (let* (($poly (== (get-state &mg-session:parameter-mode) "polymorphic"))
          ($heading (mg-session:heading $name $count (if $poly 6 0) $type)))
     (if (== $heading true)
         (let* (($new (if $poly (not (mg-session:is-said (Constant $label $_i $_t))) false))
                ($told (mg-session:constant $label $count $type none)))
           (if (and $new (== $told true))
               (let $_kept (add-atom &mg-session:said (Parameter ($name $label $count $type))) true)
               $told))
         wrong)))
; A name is new, the record declares at most MOST type variables, and its type mentions no others.
(= (mg-session:heading $name $count $most $type)
   (if (or (> $count $most) (> (mg-session:variables $type) $count)) (checker:is-wrong (TypeVariables $count))
       (if (mg-session:is-said (Name $name)) (checker:is-wrong (NamedTwice $name))
           (let $_said (add-atom &mg-session:said (Name $name)) true))))
(= (mg-session:variables $type)
   (case $type
     (((MgTypeVariable $i) (+ $i 1))
      ((MgFunctions $a $b) (let* (($n (mg-session:variables $a)) ($m (mg-session:variables $b))) (if (> $n $m) $n $m)))
      ($_ 0))))

; ---- Constants. The first record with a label tells the constant. A later one has the same type. If it has a
; value, then this is the constant in other words, which is a question for the program. Only a constant that
; was declared without a value can get one then, if the value does not rest on the constant itself, and a
; primitive gets none.
(= (mg-session:constant $label $count $type $value)
   (case (collapse (match &mg-session:said (Constant $label $c $t) (Constant $c $t)))
     ((() (let $_said (add-atom &mg-session:said (Constant $label $count $type))
            (case $value
              ((none (let* (($name (mg:constant-name $label)) ($sort (mg:type $type))) (mg-session:tell $name $count $sort () ())))
               ((value $v) (mg-session:value $label $count $type $v new))))))
      ((cons (Constant $count $type) $_more)
       (case $value
         ((none true)
          ((value $v)
           (if (if (mg-session:is-said (Value $label $_any)) true (mg-session:rests-on $v $label))
               (mg-session:same-value $label $count $type $v)
               (if (mg:is-primitive $label) (checker:is-wrong (DeclaredTwice $label))
                   (mg-session:value $label $count $type $v late)))))))
      ($_ (checker:is-wrong (DeclaredTwice $label))))))
(= (mg-session:same-value $label $count $type $value)
   (let* (($itself (mg-session:itself (mg:constant-name $label) $count)) ($sort (mg:type $type)) ($body (mg:term $value))
          ($s (mg-session:next-entry 1)) ($u (mg-session:next-entry 2)))
     (mg-session:ask (DeclaredTwice $label) $count ($sort $body) (same (of m $s) $itself (of m $u)))))
; A constant gets its value, together with the constant if it is new.
(= (mg-session:value $label $count $type $value $when)
   (let* (($_value (add-atom &mg-session:said (Value $label $value))) ($height (+ (mg-session:height $value) 1))
          ($_height (add-atom &mg-session:said (Height $label $height)))
          ($name (mg:constant-name $label)) ($itself (mg-session:itself $name $count)) ($sort (mg:type $type)) ($body (mg:term $value))
          ($level (mg-session:level $height)) ($s (mg-session:next-entry 1)) ($u (mg-session:next-entry 2)) ($h (mg-session:next-entry 3))
          ($says ((stands (of m $s) $itself (of m $u)) (height (of m $s) $itself (of m $h)))))
     (if (== $when new) (mg-session:tell $name $count $sort ($body $level) $says)
         (mg-session:tell-more $name $count ($sort $body $level) $says))))
; How many definitions stand above one another below a value. It says which one of two is opened first.
(= (mg-session:height $value)
   (case $value
     (((MgConstant $label) (case (collapse (match &mg-session:said (Height $label $n) $n)) (((cons $n $_more) $n) ($_ 0))))
      ((MgAtType $constant $_type) (mg-session:height $constant))
      ((MgApplied $f $a) (mg-session:higher $f $a)) ((MgImplies $p $q) (mg-session:higher $p $q))
      ((MgFunction $_type $b) (mg-session:height $b)) ((MgForAll $_type $b) (mg-session:height $b)) ($_ 0))))
(= (mg-session:higher $a $b) (let* (($n (mg-session:height $a)) ($m (mg-session:height $b))) (if (> $n $m) $n $m)))
(= (mg-session:level $n)
   (if (== $n 0) (construct "Ground") (let $below (mg-session:level (- $n 1)) (construct "Above" $below))))
; Whether a value mentions the constant with this label, or a constant whose value rests on it. Each value is
; looked through once.
(= (mg-session:rests-on $value $label)
   (let* (($rests (mg-session:reaches ($value) $label)) ($_seen (checker:empty &mg-session:said (Seen $_c)))) $rests))
(= (mg-session:reaches $terms $label)
   (case $terms
     ((() false)
      ((cons (MgConstant $c) $more)
       (if (== $c $label) true (let* (($values (mg-session:unseen $c)) ($all (append $values $more))) (mg-session:reaches $all $label))))
      ((cons (MgBuiltIn $n) $more)
       (let* (($labels (mg:primitive-labels $n)) ($constants (map-atom $labels $l (MgConstant $l))) ($all (append $constants $more)))
         (mg-session:reaches $all $label)))
      ((cons (MgAtType $constant $_type) $more) (mg-session:reaches (cons $constant $more) $label))
      ((cons (MgApplied $f $a) $more) (mg-session:reaches (cons $f (cons $a $more)) $label))
      ((cons (MgImplies $p $q) $more) (mg-session:reaches (cons $p (cons $q $more)) $label))
      ((cons (MgFunction $_type $b) $more) (mg-session:reaches (cons $b $more) $label))
      ((cons (MgForAll $_type $b) $more) (mg-session:reaches (cons $b $more) $label))
      ((cons (MgVariable $_i) $more) (mg-session:reaches $more $label)))))
(= (mg-session:unseen $label)
   (if (mg-session:is-said (Seen $label)) ()
       (let $_seen (add-atom &mg-session:said (Seen $label)) (collapse (match &mg-session:said (Value $label $v) $v)))))

; ---- Propositions. What stands under a label has to show the formula of a later record with this label. The
; answer is new if nothing stands there, true if it does, or why not.
(= (mg-session:before $label $count $formula)
   (case (collapse (match &mg-session:said (Proposition $label $c) $c))
     ((() new)
      ((cons $count $_more)
       (let* (($itself (mg-session:itself (mg:proposition-name $label) $count)) ($p (mg:term $formula)) ($n (mg-session:next-entry 1)))
         (mg-session:ask (DeclaredTwice $label) $count ($p) (checks $itself (of m $n)))))
      ($_ (checker:is-wrong (DeclaredTwice $label))))))
; WHY is (Axiom NAME) or (Admitted NAME).
(= (mg-session:unproved $why $label $count $formula $before)
   (if (== $before new) (let $_unproved (add-atom &mg-session:said $why) (mg-session:shown $label $count $formula)) $before))
(= (mg-session:shown $label $count $formula)
   (let* (($_said (add-atom &mg-session:said (Proposition $label $count))) ($name (mg:proposition-name $label))
          ($itself (mg-session:itself $name $count)) ($p (mg:term $formula)) ($n (mg-session:next-entry 2)))
     (mg-session:tell $name $count (construct "Proof") ($p) ((shown $itself (of m $n))))))
(= (mg-session:admitted $name $label $count $formula $before)
   (let $_closed (change-state! &mg-session:open none) (mg-session:unproved (Admitted $name) $label $count $formula $before)))
(= (mg-session:proof (Theorem $name $label $count $formula $before) $proof)
   (let* (($d (mg:proof $proof)) ($p (mg:term $formula)) ($n (mg-session:next-entry 1)) ($m (mg-session:next-entry 2))
          ($answer (mg-session:ask (ProofOf $name) $count ($d $p) (checks (of m $n) (of m $m)))))
     (if (== $answer true)
         (let* (($_open (change-state! &mg-session:open (Proved $name))) ($t (+ (get-state &mg-session:theorems) 1))
                ($_t (change-state! &mg-session:theorems $t)))
           (if (== $before new) (mg-session:shown $label $count $formula) true))
         $answer)))

; ---- Entries and constructors. The entries of a record are entered in the table m, and nothing mentions
; them after it.
(= (mg-session:next-entry $k) (+ (get-state &mg-session:next) (- $k 1)))
(= (mg-session:enter $entries)
   (if (== (checker:wrong) none)
       (let* (($n (get-state &mg-session:next)) ($next (+ $n (size-atom $entries))) ($entered (checker:enter m $n $entries)))
         (if (== $entered true) (let $_next (change-state! &mg-session:next $next) true) $entered))
       wrong))
(= (mg-session:release $n $count)
   (if (== $n (get-state &mg-session:next)) true
       (checker:release m (mg-session:numbers $n $count))))
(= (mg-session:numbers $n $count) (if (== $count 0) () (let $more (mg-session:numbers (+ $n 1) (- $count 1)) (cons $n $more))))
; A question about these entries, for all types: true, or why the answer is not yes.
(= (mg-session:ask $what $count $entries $judgment)
   (let* (($n (mg-session:next-entry 1)) ($entered (mg-session:enter $entries)) ($question (mg-session:for-all-types $count $judgment))
          ($answer (if (== $entered true) (checker:ask-about $what $question) $entered))
          ($_done (mg-session:release $n (size-atom $entries))))
     (case $answer (((Yes $_parts) true) ($_ $answer)))))
; A constructor at COUNT types with this sort. The first entry is the sort, the others are ENTRIES, and
; STATEMENTS mention them.
(= (mg-session:tell $name $count $sort $entries $statements)
   (let* (($n (mg-session:next-entry 1)) ($m (mg-session:next-entry 1)) ($last (+ $n (+ (size-atom $entries) 1)))
          ($scheme (mg-session:scheme $count 0 $sort)) ($all (append (cons $sort $entries) ($scheme)))
          ($entered (mg-session:enter $all))
          ($constructor (if (== $count 0) (result-sort $name (of m $n)) (telescope $name (of m $last))))
          ($said (mg-session:each-for-all-types $count $statements))
          ($told (if (== $entered true) (checker:extend $constructor $said) $entered))
          ($_done (mg-session:release $n (+ (size-atom $entries) 2))))
     $told))
; Statements about a constructor that is there. They mention these entries.
(= (mg-session:tell-more $name $count $entries $statements)
   (let* (($n (mg-session:next-entry 1)) ($entered (mg-session:enter $entries))
          ($said (mg-session:each-for-all-types $count $statements))
          ($told (if (== $entered true) (mg-session:each-given $name 1 $said) $entered))
          ($_done (mg-session:release $n (size-atom $entries))))
     $told))
(= (mg-session:each-given $name $k $statements)
   (case $statements
     ((() true)
      ((cons $statement $more)
       (let $given (checker:given (later $name $k) $statement)
         (if (== $given true) (mg-session:each-given $name (+ $k 1) $more) $given))))))
(= (mg-session:scheme $count $i $sort)
   (if (== $i $count) (app "result" $sort)
       (let $more (mg-session:scheme $count (+ $i 1) $sort) (app "Pi" "Sort" (abstract (name $i "Sort") $more)))))
; The types are names, @0 and so on.
(= (mg-session:type-name $i) (str:string->symbol (str:concat "@" (str:number->string $i))))
(= (mg-session:type-names $i $count)
   (if (== $i $count) () (let* (($x (mg-session:type-name $i)) ($more (mg-session:type-names (+ $i 1) $count))) (cons $x $more))))
(= (mg-session:itself $name $count) (let $types (mg-session:type-names 0 $count) (cons $name $types)))
(= (mg-session:for-all-types $count $judgment)
   (if (== $count 0) $judgment
       (let* (($types (mg-session:type-names 0 $count)) ($bindings (map-atom $types $x (binding $x "Sort"))))
         (sequent (cons context $bindings) $judgment))))
(= (mg-session:each-for-all-types $count $statements)
   (case $statements
     ((() ())
      ((cons $j $more)
       (let* (($x (mg-session:for-all-types $count $j)) ($rest (mg-session:each-for-all-types $count $more))) (cons $x $rest))))))
