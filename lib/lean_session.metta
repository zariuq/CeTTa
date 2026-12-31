; Checks a file that Lean exports, by a compiled definition of Lean's logic.
;
;   (lean-session:check RECEIVER PROGRAM FILE)
;   (lean-session:check-by RECEIVER TEXT SOURCE)   the same with the text of the program, and with
;                                                  (File PATH) or (Lines LINES)
;
; PROGRAM is the file with the compiled definition, a program of the calculus. The reader of Lean's
; files, lean_statements, tells a receiver what FILE states. The receiver Session keeps a session of
; the calculus with this program: it puts the entries into tables of the session and asks for what
; is stated. A declaration is asked as it stands in the file, a theorem with its proof. Of a theorem
; the later declarations see only the statement. Another receiver may stand between the reader and
; Session, if it passes on what it hears (lean_axioms).
;
; The answer is (Checked VERDICT (asked N) (computed K) (axioms (NAME ...)) (aside (NAME ...))): the
; verdict of the reader, how many statements were asked, how many types were computed for the
; reader, the axioms of the file, and what it marks as unsafe or partial, which is not checked.
; In (Invalid N LINE WHY) the reason WHY is one of the reader, or one of these:
;   (NotAdmitted SENTENCE)       no proof was found for this sentence
;   (NotClosed SENTENCE)         it has a variable or a level that nothing binds
;   (TypeMismatch SENTENCE)      a typed observation of the submitted witness disagrees
;                                with the required result. Another proof may work.
;   (Disproved SENTENCE)         every proposition follows from the type of the declaration: the
;                                program has a proof of this
; (Declined N LINE (AxiomPolicy NAME)) leaves a well-formed assumption outside the chosen policy.
;   (lean-session:use-policy NAME)   "open" allows extra assumptions, "standard" allows just the three
;                                  from the library, "sealed" allows none. A new process starts open.
; In (Undecided N LINE WHY) nothing is said about the file, because of one of these:
;   (MissingEquation NAME)       the comparison may depend on external computation at NAME
;   (NoProof SENTENCE END)       the search ended without a proof, and it does not show that there is
;                                none: it takes the first answer to some of its questions. END is
;                                what the machine says, undecided or needs-obligations; or it is
;                                answered, when a computed type has several forms
;   (Limit SENTENCE NAME)        the question met a limit: budget, with which a larger budget may
;                                help, or memory, depth or size
;   (NoAnswer SENTENCE WHY)      the program does not know such a question
;   (NoProgram WHY)              PROGRAM is no program
;   (NoFile FILE WHY)            FILE, which the session itself needs, cannot be read
;
; A line of FILE is a JSON text. json:parse of CeTTa reads it, or its grammar does:
;   (lean-session:use-reader NAME)   what reads the lines from now on. json is json:parse. transform is
;                                a session of the calculus with the program that derives the trees of
;                                JSON texts, and parser is a parser of this cetta, both made from the
;                                grammar langdef/json/JsonSyntax.module (json_source). All three find the
;                                same in a line. It is true, or false for another NAME, and a directive
;                                of its own, since it loads a library
; By the grammar WHY says for a line that is no JSON text where it goes wrong: (NoParse LINE COLUMN
; (expected ...)) or (NoToken LINE COLUMN), as checker:read does, or (NoValue LINE). If the text of a
; line met a limit, its question is (text LINE).
;
; What a session is, how a question ends and how much work it may take is in checker_session, for the
; files of all provers.
!(import! &self "checker_session.metta")
!(import! &self "json_source.metta")
!(import! &self "lean_statements.metta")
!(import! &self "lean_assignments.metta")
!(change-state! &checker:budget 1000000000000)
!(bind! &lean-session:program (new-state none))
!(bind! &lean-session:computed (new-state 0))
!(bind! &lean-session:hints (new-state 0))
; With true it is said which question comes next, by its number, from zero on, and the line of the
; file.
!(bind! &lean-session:shows (new-state false))
; The reason for which a question is not decided.
!(bind! &lean-session:stopped (new-state none))
; The names of the axioms, and of what is marked as unsafe or partial, the last one first.
!(bind! &lean-session:axioms (new-state ()))
!(bind! &lean-session:aside (new-state ()))
!(bind! &lean-session:profile (new-state "open"))
(= (lean-session:use-policy $name)
   (if (is-member $name ("open" "standard" "sealed"))
       (let $_set (change-state! &lean-session:profile $name) true) false))
; The table asked has the terms of the questions about computed types and of their answers. The next
; one gets this number.
!(bind! &lean-session:next (new-state 0))
; A hint can request a smaller first admission attempt or an early disproof.
; The remaining attempts concern only this line and this exact scheme.
!(bind! &lean-session:remaining (new-state none))
; What reads the lines by their grammar. It is made when the first line comes, and kept for the next file.
!(bind! &lean-session:parser (new-state none))
(= (lean-session:use-reader $name)
   (if (== $name "json") (let $_reads (change-state! &statement:reads json:parse) true)
       (let* (($_parser (change-state! &lean-session:parser none))
              ($_reads (change-state! &statement:reads lean-session:json)))
         (checker:use-reader $name))))
(= (lean-session:source-parser)
   (case (get-state &lean-session:parser)
     ((none (let* (($parser (json:source-parser)) ($_kept (change-state! &lean-session:parser $parser))) $parser))
      ($parser $parser))))
(= (lean-session:json $text)
   (let* (($parser (lean-session:source-parser)) ($line (get-state &statement:line)))
     (case (json:read $parser $text $line)
       (((Value $value) $value)
        ((NoParse $n $column $expected) (statement:stop (NoParse $n $column $expected)))
        ((NoToken $n $column) (statement:stop (NoToken $n $column)))
        ((NoValue $n) (statement:stop (NoValue $n)))
        ((NotRead (NoText $n $column)) (statement:stop (NoText $n $column)))
        ((Limited $name) (lean-session:stop (Limit (text $line) $name)))
        ($why (lean-session:stop (NoAnswer (text $line) $why)))))))
(= (lean-session:check $receiver $program $file)
   (let $text (checker:definition $program) (lean-session:check-by $receiver $text (File $file))))
(= (lean-session:check-by $receiver $text $source)
   (let* (($_program (change-state! &lean-session:program $text)) ($_begun (checker:begin))
          ($_computed (change-state! &lean-session:computed 0))
          ($_stopped (change-state! &lean-session:stopped none))
          ($found (statement:source $source $receiver)) ($stopped (get-state &lean-session:stopped))
          ($verdict (lean-session:unless $stopped $found)) ($n (get-state &checker:asked))
          ($k (get-state &lean-session:computed))
          ($axioms (reverse (get-state &lean-session:axioms)))
          ($aside (reverse (get-state &lean-session:aside))))
     (Checked $verdict (asked $n) (computed $k) (axioms $axioms) (aside $aside))))
; Both an undecided declaration and an invalid one end this file.
(= (lean-session:unless $stopped $verdict)
   (case ($stopped $verdict)
     (((none (Invalid $n $line ExportVersion)) (Undecided $n $line ExportVersion))
      (((AxiomPolicy $name) (Invalid $n $line $_why)) (Declined $n $line (AxiomPolicy $name)))
      ((none $_verdict) $verdict) (($_reason (Invalid $n $line $_why)) (Undecided $n $line $stopped))
      ($_ $verdict))))
(= (lean-session:stop $reason)
   (let $_stopped (change-state! &lean-session:stopped $reason) (statement:stop $reason)))
; Publishing a declaration still requires the ordinary judgment. A
; refusal in a theory without a literal equation need not be a refusal
; in the stock kernel. Restrict only the affected questions.
(= (lean-session:missing $sentence)
   (case $sentence
     (((publish $_c $m) (statement:missing $m))
      ((assumes $_c $m $_ps $_t) (statement:missing $m))
      ((also $m) (statement:missing $m))
      ((header $_depth $m) (statement:missing $m))
      ((signature $m) (statement:missing $m))
      ($_ none))))
(= (lean-session:unavailable $op $sentence)
   (let $name (statement:spelled $op)
     (case (collapse (lean-session:external-reason $op $sentence))
       (((cons $reason ()) (statement:stop ($reason $name)))
        ($_ (lean-session:stop (MissingEquation $name)))))))
; A name can select a second test on a refused equation. It cannot
; authorize evaluation. The definition checks the declaration, both
; operands and the claimed result before giving a reason.
(= (lean-session:external-reason $c (publish $_name $m))
   (let* ((($p $x) (statement:parts $c)) ((0 "Nat") (statement:parts $p))
          (true (statement:among $x ("add" "sub" "mul" "pow" "shiftLeft")))
          ($o (statement:as-entry (statement:operation $x)))
          ($large (if (statement:among $x ("pow" "shiftLeft"))
                      (let $max (statement:digits 4294967295)
                        (lean-session:external-test (externalCount (of in $c) $o (of made $max) $m)))
                      false)))
     (if $large CountOutOfRange
         (if (lean-session:external-test (externalMismatch (of in $c) $o $m))
             LiteralMismatch (empty)))))
(= (lean-session:external-test $question)
   (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
          ($cap (get-state &checker:budget)))
     (case (tcalc:command $s (ask said $question (budget $cap)))
       ((((cons asked (cons answered $_rest))) true) ($_ false)))))
; What was told or asked is done, or it ended for a reason of checker_session. The reader writes no
; term that is not formed, but a file can have one with a variable that nothing binds.
(= (lean-session:ends $sentence $end)
   (case $end
     ((true true)
      ((NotAdmitted $_what)
       (case (lean-session:missing $sentence)
         ((none (statement:stop (NotAdmitted $sentence)))
          ($op (lean-session:unavailable $op $sentence)))))
      ((Limited budget)
       (let* (($cap (get-state &checker:second-budget))
              ($limit (Limit $sentence budget)))
         (if (and (> $cap 0) (< $cap (get-state &checker:budget)))
             (lean-session:explain $sentence $limit)
             (lean-session:stop $limit))))
      ((Limited $name) (lean-session:stop (Limit $sentence $name)))
      ((NoProof $_what $how) (lean-session:explain $sentence (NoProof $sentence $how)))
      (($_kind $why)
       (if (lean-session:not-closed $why) (statement:stop (NotClosed $sentence))
           (lean-session:stop (NoAnswer $sentence $why)))))))
(= (lean-session:later $m $order)
   (let* (($line (get-state &statement:line))
          ($_scheduled (change-state! &lean-session:remaining (For $line $m $order))))
     true))
; The budget applies separately to each question. An unfinished
; admission and an unfinished diagnostic together give no verdict.
(= (lean-session:explain $sentence $unresolved)
   (case (lean-session:missing $sentence)
     ((none (case (lean-session:diagnose $sentence (get-state &checker:budget))
              ((none (lean-session:stop $unresolved))
               ($why (statement:stop ($why $sentence))))))
      ($op (case $unresolved
             (((Limit $_what $_name) (lean-session:stop $unresolved))
              ($_ (lean-session:unavailable $op $sentence))))))))
(= (lean-session:diagnose $sentence $cap)
   (case $sentence
     (((publish $_c $m)
       (let $order (lean-session:order $m) (lean-session:reasons $order $m $cap)))
      ((also $m) (lean-session:reasons (disprove) $m $cap))
      ($_ none))))
(= (lean-session:order $m)
   (let $line (get-state &statement:line)
     (case (get-state &lean-session:remaining)
       (((For $line $m $order) $order)
        ($_ (if (lean-session:query-answered compareFirst $m)
                (checkWitness checkProducts disprove) (disprove checkWitness checkProducts)))))))
; Only a positive answer to a separate question warrants a refusal.
; In particular, a theorem can be true even when its witness has the wrong type.
(= (lean-session:reasons () $_m $_cap) none)
(= (lean-session:reasons (cons checkWitness $rest) $m $cap)
   (if (== (lean-session:mismatch $m $cap) answered)
       TypeMismatch (lean-session:reasons $rest $m $cap)))
; The first ordered search can exhaust its turn before it reaches
; the data that separate the two terms. Give it a later turn too.
(= (lean-session:reasons (cons checkSeparation $rest) $m $cap)
   (if (lean-session:compare-in-order separates $m $cap)
       TypeMismatch (lean-session:reasons $rest $m $cap)))
; Without an earlier request for separation, look only for a product
; bound. A record has its own comparison and independent disproofs.
(= (lean-session:reasons (cons checkProducts $rest) $m $cap)
   (if (lean-session:compare-in-order productMismatch $m (min $cap (get-state &checker:second-budget)))
       TypeMismatch (lean-session:reasons $rest $m $cap)))
(= (lean-session:reasons (cons disprove $rest) $m $cap)
   (if (lean-session:refuted $m $cap)
       Disproved (lean-session:reasons $rest $m $cap)))
(= (lean-session:query-answered $which $m)
   (let* (($_number (lean-session:number)) ($s (get-state &checker:session)))
     (case (tcalc:ask $s said ($which $m))
       (((cons $_op (cons answered $_terms)) true) ($_ false)))))
; A disproof establishes that every proposition follows from the submitted
; statement. With additional axioms this could expose a contradiction in
; the assumptions, so only try it with the library axioms.
(= (lean-session:refuted $m $cap)
   (if (lean-session:library-axioms (get-state &lean-session:axioms))
       (== (lean-session:probe refuted $m $cap) answered)
       false))
(= (lean-session:library-axioms $names)
   (case $names
     ((() true)
      ((cons $name $more)
       (if (== (lean-session:policy $name) none) false (lean-session:library-axioms $more))))))
(= (lean-session:not-closed $why)
   (let $kind (checker:among $why (checker:unformed)) (is-member $kind (index name))))

(= (statement:tell Session $sentence)
   (case $sentence
     (((begin) (lean-session:begin))
      ((terms $table $first $entries)
       (let $end (checker:enter $table $first $entries) (lean-session:ends (terms $table $first) $end)))
      ((compare-body $m)
       (if (lean-session:query-answered compareFirst $m)
           (lean-session:later $m (checkWitness checkProducts disprove))
           (lean-session:later $m (disprove checkWitness checkProducts))))
      ((challenge $m)
       (if (lean-session:refuted $m (get-state &checker:budget)) (statement:stop (Disproved $sentence))
           (lean-session:later $m (checkWitness checkProducts))))
      ; What is asked and admitted is published, and nothing else.
      ((publish $c $m) (lean-session:publish $sentence ("Sealed") $c $m))
      ((header $depth $m)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:ask $s said (header $depth $m))))
         (lean-session:asked $sentence $answer)))
      ((signature $m)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:ask $s said (signature $m))))
         (lean-session:asked $sentence $answer)))
      ((also $m)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:ask $s said (admitted ("Sealed") $m))))
         (lean-session:asked $sentence $answer)))
      ((assumes $c $m $ps (of ie $t)) (lean-session:assumed $sentence $c $m $ps $t))
      ((aside $c) (lean-session:note &lean-session:aside $c))
      ((hint $line) (lean-session:hint $sentence $line)))))
; The declaration interface belongs to the compiled session image.
; Opening a file creates new term tables and an empty collection of lines.
(= (lean-session:begin)
   (let* (($_next (change-state! &lean-session:next 0)) ($definition (get-state &lean-session:program))
          ($_schedule (change-state! &lean-session:remaining none))
          ($_images (assignment:begin))
          ($_axioms (change-state! &lean-session:axioms ()))
          ($_aside (change-state! &lean-session:aside ())))
     (case (checker:open $definition ())
       ((true true) ($why (lean-session:stop $why))))))
(= (lean-session:number)
   (let* (($n (get-state &checker:asked)) ($line (get-state &statement:line))
          ($_shown (if (get-state &lean-session:shows) (println! (Asking $n $line)) true)))
     (checker:count)))
; How the question ended. The evidence is not asked for: a term that is shared would be written out
; there at every place where it stands.
(= (lean-session:asked $sentence $answer)
   (case $answer
     (((Error $_call $why) (let $end (checker:stopped $why) (lean-session:ends $sentence $end)))
      ((cons $_operation (cons $end $_terms))
       (if (== $end answered) true
           (let $why (checker:ended $sentence $end) (lean-session:ends $sentence $why)))))))
; Publication is the sole state change. The proof and projection must
; have produced exactly one statement. No open, failed, or ambiguous
; request may put its candidate in the context of later declarations.
(= (lean-session:publish $sentence $policy $c $m)
   (let* (($line (get-state &statement:line)) ($order (get-state &lean-session:remaining))
          ($command (publish $policy $c $m)))
     (case $order
       (((For $line $m (checkWitness checkProducts disprove))
         (lean-session:try-publish $sentence $command $m))
        ($_ (lean-session:send $sentence $command))))))
(= (lean-session:send $sentence $command)
   (let* (($retry (get-state &checker:second-budget))
          ($full (get-state &checker:budget)))
     (if (and (> $retry 0) (< $retry $full))
         (let* (($start (min (* 128 $retry) $full))
                ($rounds (lean-session:turns $start $full))
                ($first (lean-session:opening $sentence (* 8 $retry) $start $rounds)))
           (lean-session:attempt $sentence $command $first))
         (lean-session:ordinary $sentence $command))))
; A statement marked for disproof may have a short counterexample
; even when computing its terms is costly. Try a short fair admission
; and its diagnostic before unfolding those terms in source order.
(= (lean-session:opening $sentence $brief $start $rounds)
   (let $line (get-state &statement:line)
     (case ($sentence (get-state &lean-session:remaining))
       ((((publish $_name $m) (For $line $m (disprove checkWitness checkProducts)))
         (if (< $brief $start)
             (cons (budget $brief) (cons (diagnose $brief) $rounds))
             $rounds))
        ($_ $rounds)))))
; Try the source order first. A fair turn still gets the same
; allowance before the next diagnostic. The last ordinary turn
; retains the full requested budget.
(= (lean-session:turns $cap $full)
   (if (< $cap $full)
       (let $next (min (* 8 $cap) $full)
         (cons (budget $cap in-order)
           (cons (budget $cap) (cons (diagnose (/ $cap 32)) (lean-session:turns $next $full)))))
       ((budget $full in-order))))
(= (lean-session:attempt $sentence $command ())
   (lean-session:ordinary $sentence $command))
(= (lean-session:attempt $sentence $command (cons $step $rest))
   (case $step
     (((diagnose $cap)
       (case (lean-session:interim $sentence $cap)
         ((none (lean-session:attempt $sentence $command $rest))
          ($why (statement:stop ($why $sentence))))))
      ($profile
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:command $s (ask said $command $profile))))
         (case $answer
           ((((cons asked (cons incomplete $_tail))) (lean-session:attempt $sentence $command $rest))
            (((cons asked (cons undecided $_tail))) (lean-session:attempt $sentence $command $rest))
            (($one) (lean-session:publication $sentence $command $one))
            ($error (lean-session:asked $sentence $error)))))))))
(= (lean-session:interim $sentence $cap)
   (if (== (lean-session:missing $sentence) none) (lean-session:diagnose $sentence $cap) none))
(= (lean-session:ordinary $sentence $command)
   (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
          ($answer (tcalc:ask $s said $command)))
     (lean-session:publication $sentence $command $answer)))
(= (lean-session:publication $sentence (publish $_policy $c $_m) $answer)
   (case $answer
     (((asked answered (cons terms (cons said $_entries)) ($statement))
       (let* (($ref (lean-session:reference said $statement))
              ($issued (checker:given (publication $c) (issued $c $ref))))
         (lean-session:ends $sentence $issued)))
      ((cons asked (cons answered $_other)) (lean-session:stop (NoAnswer $sentence ambiguous)))
      ($other (lean-session:asked $sentence $other)))))

; A projection can force a large field even if the submitted proof is an
; immediate conversion. A capped question shares the publication check
; above. Only an exhausted allowance permits an intervening comparison.
(= (lean-session:try-publish $sentence $command $m)
   (let* (($cap (get-state &checker:second-budget))
          ($full (get-state &checker:budget)))
     (if (and (> $cap 0) (< $cap $full))
         (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
                ($answer (tcalc:command $s (ask said $command (budget $cap)))))
           (case $answer
             ((((cons asked (cons incomplete $_tail))) (lean-session:after-cut $sentence $command $m $cap))
              (($one) (lean-session:publication $sentence $command $one))
              ($error (lean-session:asked $sentence $error)))))
         (lean-session:send $sentence $command))))
; A diagnostic can force both sides of an equation whose proof only
; unfolds a single step. Bound this early question too. An unfinished
; probe can run at full budget only if ordinary admission needs it.
(= (lean-session:probe $which $m $cap)
   (let* (($_number (lean-session:number)) ($s (get-state &checker:session)))
     (case (tcalc:command $s (ask said ($which $m) (budget $cap)))
       ((((cons asked (cons $end $_terms))) $end)
        ($other $other)))))
; The statement can contain an impossible application even when its
; proof is expensive to infer. Give the two searches separate turns.
; A positive answer to either settles the question. If the first one
; ran out of work, keep it eligible for the later, larger allowance.
(= (lean-session:mismatch $m $cap)
   (if (== (statement:missing $m) none) (lean-session:known-mismatch $m $cap) undecided))
(= (lean-session:known-mismatch $m $cap)
   (case (lean-session:probe misapplied $m $cap)
     ((answered answered)
      ($calls
       (case (lean-session:probe incompatible $m $cap)
         ((answered answered)
          ($other (if (== $calls incomplete) incomplete $other))))))))
(= (lean-session:after-cut $sentence $command $m $cap)
   (case (lean-session:mismatch $m $cap)
     ((answered (statement:stop (TypeMismatch $sentence)))
      (incomplete
       (if (lean-session:compare-in-order separates $m (lean-session:comparison-turn $m $cap))
           (statement:stop (TypeMismatch $sentence))
           (let $_scheduled (lean-session:later $m (checkSeparation checkWitness disprove))
             (lean-session:send $sentence $command))))
      ($_ (let $_scheduled (lean-session:later $m (disprove checkProducts))
            (lean-session:send $sentence $command))))))
(= (lean-session:comparison-turn $m $cap)
   (if (lean-session:query-answered alongInput $m)
       (min (get-state &checker:budget) (* 1024 $cap)) $cap))
; Follow the first alternative before opening unrelated expansions.
; Only a positive mismatch can settle this question.
(= (lean-session:compare-in-order $which $m $cap)
   (if (> $cap 0)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session)))
         (case (tcalc:command $s (ask said ($which $m) (budget $cap in-order)))
           ((((cons asked (cons answered $_terms))) true) ($_ false))))
       false))
; Ask the definition without extending the theory. Even an excluded axiom has to be a type
; before the result may be a policy decline.
(= (lean-session:require $sentence $policy $m)
   (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
          ($answer (tcalc:ask $s said (admitted $policy $m))))
     (lean-session:asked $sentence $answer)))
(= (lean-session:assumed $sentence $c $m $ps $t)
   (let* (((of in $n) $c) ($name (statement:spelled $n)) ($role (lean-session:policy $name))
          ($profile (get-state &lean-session:profile)))
     (if (or (== $profile "sealed") (and (== $profile "standard") (== $role none)))
         (let $_formed (lean-session:require $sentence ("Open") $m) (lean-session:stop (AxiomPolicy $name)))
         (let* (($_valid (if (== $role none) true
                             (let $_shape (lean-session:require $sentence $role $m)
                               (statement:hold (lean-session:library $role $ps $t) (NotAdmitted $sentence)))))
                ($_issued (lean-session:publish $sentence ("Open") $c $m)))
           (lean-session:note &lean-session:axioms $c)))))
; LeanAxioms recognizes mathematical structure independently of the spelling of a library.
; The export also fixes which names and universe binders these three declarations refer to.
; Read occurrences only after the definition has matched the bounded statement.
(= (lean-session:library $role $ps $t)
   (let $refs (lean-session:references $t)
     (case $role
       ((("Propext") (and (and (== $ps ()) (== $refs ("Iff" "Eq")))
                          (and (lean-session:family "Iff" Mono (Intro 2 2))
                               (lean-session:family "Eq" Poly Refl))))
        (("Choose") (and (and (lean-session:generic $ps $t) (== $refs ("Nonempty")))
                         (lean-session:family "Nonempty" Poly (Intro 1 1))))
        (("Sound") (and (lean-session:generic $ps $t) (== $refs ("Eq" "Quot" "Quot.mk" "Quot.mk"))))
        ($_ false)))))
; The first domain must use the single bound universe itself. A spare parameter and a fixed
; instance of the same axiom would have different clients.
(= (lean-session:generic $ps $t)
   (case (collapse (let* (((Product $_x $_info $a $_b) (statement:term-at $t))
                          ((Sort $l) (statement:term-at $a))
                          ((Param $p) (statement:level-at $l)))
                     (statement:first-name $p)))
     (((cons $u ()) (== $ps ($u))) ($_ false))))
; Check the family before specialization. In particular, seeing Eq only at Prop does not
; distinguish a polymorphic equality from a family fixed at that single universe.
(= (lean-session:family $name $levels $constructor)
   (let* (($d (statement:named 0 ($name)))
          ($found (collapse
            (let* (($ps (match &statement:constants (Types $d $ps 1) $ps))
                   (($np $ni $t) (match &statement:constants (Type $d 0 $d $np $ni 1 $t) ($np $ni $t)))
                   (($c $nf) (match &statement:constants (Constructor $d 0 0 $c $_ctor $nf) ($c $nf)))
                   ($shape (case $constructor
                             ((Refl true)
                              ((Intro $params $fields)
                               (and (== ($np $ni $nf) ($params 0 $fields))
                                    (== $c (statement:named $d ("intro")))))))))
              (and $shape (if (== $levels Mono) (== $ps ()) (lean-session:generic $ps $t)))))))
     (== $found (true))))
(= (lean-session:references $e)
   (case (statement:term-at $e)
     (((Product $_x $_info $a $b) (append (lean-session:references $a) (lean-session:references $b)))
      ((App $f $a) (append (lean-session:references $f) (lean-session:references $a)))
      ((Constant $c $_us) (let $name (statement:spelled (statement:first-name $c)) ($name)))
      ((Bound $_i) ()) ((Sort $_u) ()) ($_ (other)))))
; The policy that admits this axiom alone (LeanAxioms).
(= (lean-session:policy $name)
   (case $name
     (("propext" ("Propext")) ("Classical.choice" ("Choose")) ("Quot.sound" ("Sound")) ($_ none))))
(= (lean-session:note $list (of in $c))
   (let* (($name (statement:spelled $c)) ($names (get-state $list)) ($all (cons $name $names)))
     (change-state! $list $all)))
; A hint is taken as it is told, without a question, because it claims nothing. So it can only be
; one of these judgments, by which the definition says what is tried first.
(= (lean-session:hint $sentence $line)
   (let* (((cons $family $_parts) $line)
          (true (is-member $family (earlierProof eager height suggested serves compares equates loops chooses sample
                                    witness)))
          ($n (get-state &lean-session:hints)) ($_next (change-state! &lean-session:hints (+ $n 1)))
          ($end (checker:given (hint $n) $line)))
     (lean-session:ends $sentence $end)))

; What the reader asks before it states a declaration. Whether another one would be admitted is a
; question like those of the declarations, but nothing is wrong with the file if it has no answer. Every
; other end is that of the file, as for a declaration.
(= (statement:computed Session $question $levels $variables)
   (case $question
     (
      ((Candidate $m)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:ask $s said (admitted ("Sealed") $m))))
         (case $answer (((cons $_op (cons answered $_out)) (Ready)) ($_ (empty))))))
      ((Admitted $m)
       (let* (($_number (lean-session:number)) ($s (get-state &checker:session))
              ($answer (tcalc:ask $s said (admitted ("Sealed") $m))))
         (case $answer
           (((cons $_operation (cons answered $_terms)) (Admitted))
            ((cons $_operation (cons empty $_terms)) (NotAdmitted))
            ((cons $_operation (cons refused $_terms)) (NotAdmitted))
            ($_ (lean-session:asked $question $answer))))))
      ($_ (lean-session:type $question $levels $variables)))))
; What a type is when it is computed. The question is asked under the level parameters and the
; variables with their types.
(= (lean-session:type $question $levels $variables)
   (let* (($_k (change-state! &lean-session:computed (+ 1 (get-state &lean-session:computed))))
          ($bound (lean-session:levels $levels (lean-session:variables $variables)))
          ($context (cons context $bound)))
     (case $question
       (((Telescope $a) (lean-session:arity $context $a))
        ((Applied $m)
         (let ($t) (lean-session:answer $context (type $m)) (lean-session:arity $context $t)))
        ((Fields $a)
         (let (cons $shown $_universe) (lean-session:answer $context (displayed $a)) (Type $shown)))))))
(= (lean-session:arity $context $a)
   (let* ((($type $_universe) (lean-session:answer $context (telescope $a)))
          (($places $level) (lean-session:answer $context (counted $type)))
          ($count (lean-session:count $places)))
     (Arity $type $count $level)))
; The context: a binding for each name, and what is known of it.
(= (lean-session:levels $levels $more)
   (case $levels
     ((() $more)
      ((cons $p $rest)
       (let* (($after (lean-session:levels $rest $more)) ($name (lean-session:name $p)))
         (cons (binding $name "Level") (cons (given (parameter $name)) $after)))))))
(= (lean-session:variables $variables)
   (case $variables
     ((() ())
      ((cons (Variable $v $type) $rest)
       (let* (($after (lean-session:variables $rest)) ($name (lean-session:name $v)))
         (cons (binding $name "Expr") (cons (given (declared $name $type)) $after)))))))
(= (lean-session:name $v) (let $n (lean-session:enter ((name $v))) (of asked $n)))
; The parts of the only answer to a question. There is no result if it has no answer. With several
; answers it is not decided, because none of them is better than the others.
(= (lean-session:answer $context $judgment)
   (let* (($s (get-state &checker:session)) ($question (sequent $context $judgment)))
     (case (tcalc:ask $s asked $question)
       (((cons asked (cons answered (cons (cons terms (cons asked (cons $first $entries)))
           (cons $parts ()))))
         (let $_kept (lean-session:keep $entries $first) (lean-session:parts $parts)))
        ((cons asked (cons empty $_more)) (empty))
        ((cons asked (cons refused $_more)) (empty))
        ((cons asked (cons $end $_more))
         (let $why (checker:ended $judgment $end) (lean-session:ends $judgment $why)))
        ((Error $_call $why)
         (if (lean-session:not-closed $why) (empty)
             (let $end (checker:stopped $why) (lean-session:ends $judgment $end))))
        ($other (lean-session:stop (NoAnswer $judgment $other)))))))
(= (lean-session:reference $table $part)
   (case $part (((of $_source $_n) $part) ($index (of $table $index)))))
(= (lean-session:parts $parts)
   (map-atom $parts $entry (lean-session:reference asked $entry)))
; New entries of the table asked: the number of the first one.
(= (lean-session:enter $entries)
   (let* (($first (get-state &lean-session:next)) ($end (checker:enter asked $first $entries)))
     (case $end
       ((true (let $_kept (lean-session:keep $entries $first) $first))
        ($_ (lean-session:ends (terms asked $first) $end))))))
(= (lean-session:keep $entries $first)
   (let* (($_kept (checker:keep $entries $first)) ($next (+ $first (size-atom $entries))))
     (change-state! &lean-session:next $next)))
; How many places come before this one. The reader's table place has the place K as its entry K.
(= (lean-session:count $place)
   (case $place
     (((of place $k) $k)
      ((of asked $n)
       (case (checker:entry $n)
         (((app "@tuple" $_next $m) (+ 1 (lean-session:count-from $m))) ((app "@tuple" $_first) 0)))))))
(= (lean-session:count-from $m)
   (case $m
     (((of $table $n) (lean-session:count (of $table $n)))
      ($n (lean-session:count (of asked $n))))))
