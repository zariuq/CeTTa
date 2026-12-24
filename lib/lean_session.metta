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
; In (Refused N LINE WHY) the reason WHY is one of the reader, or one of these:
;   (NotAdmitted SENTENCE END)   the question about this sentence ended with refused or undecided
;   (NotClosed SENTENCE)         it has a variable or a level that nothing binds
; Three reasons say nothing about the file:
;   (Limit SENTENCE NAME)        the question met a limit: budget, with which a larger budget may
;                                help, or memory, depth or size
;   (NoAnswer SENTENCE WHY)      the program does not know such a question
;   (NoProgram WHY)              PROGRAM is no program
!(import! &self tcalc)
!(import! &self system)
!(import! &self "lean_statements.metta")
!(bind! &lean-session:program (new-state none))
!(bind! &lean-session:session (new-state none))
!(bind! &lean-session:asked (new-state 0))
!(bind! &lean-session:computed (new-state 0))
!(bind! &lean-session:hints (new-state 0))
; The work that one question may take. A question that needs more has met a limit.
!(bind! &lean-session:budget (new-state 1000000000000))
; With true it is said which question comes next, by its number, from zero on, and the line of the
; file.
!(bind! &lean-session:shows (new-state false))
; The reason for which there is no answer to a question, when it says nothing about the file.
!(bind! &lean-session:stopped (new-state none))
; The names of the axioms, and of what is marked as unsafe or partial, the last one first.
!(bind! &lean-session:axioms (new-state ()))
!(bind! &lean-session:aside (new-state ()))
; The table asked has the terms of the questions about computed types and of their answers. Its
; entries, (Entry N FORM), are kept to read an answer, and the next one gets this number.
!(bind! &lean-session:next (new-state 0))
!(bind! &lean-session:entries (new-space))
(= (lean-session:check $receiver $program $file)
   (let* (($read (fs:read-text $program))
          ($text (case $read (((Error $_call $why) (NoText $why)) ($_ $read)))))
     (lean-session:check-by $receiver $text (File $file))))
(= (lean-session:check-by $receiver $text $source)
   (let* (($_program (change-state! &lean-session:program $text))
          ($_asked (change-state! &lean-session:asked 0))
          ($_computed (change-state! &lean-session:computed 0))
          ($_stopped (change-state! &lean-session:stopped none))
          ($_axioms (change-state! &lean-session:axioms ()))
          ($_aside (change-state! &lean-session:aside ()))
          ($found (statement:source $source $receiver)) ($stopped (get-state &lean-session:stopped))
          ($verdict (lean-session:unless $stopped $found)) ($n (get-state &lean-session:asked))
          ($k (get-state &lean-session:computed))
          ($axioms (reverse (get-state &lean-session:axioms)))
          ($aside (reverse (get-state &lean-session:aside))))
     (Checked $verdict (asked $n) (computed $k) (axioms $axioms) (aside $aside))))
; The reader may refuse a declaration because there was no answer. Then this is the reason.
(= (lean-session:unless $stopped $verdict)
   (case ($stopped $verdict)
     (((none $_verdict) $verdict) (($_reason (Refused $n $line $_why)) (Refused $n $line $stopped))
      ($_ $verdict))))
(= (lean-session:stop $reason)
   (let $_stopped (change-state! &lean-session:stopped $reason) (statement:refuse $reason)))
; What the machine says when it does not take a request.
(= (lean-session:not-taken $sentence $why)
   (if (lean-session:not-closed $why) (statement:refuse (NotClosed $sentence))
       (let $limit (lean-session:limit $why)
         (lean-session:stop
           (if (== $limit none) (NoAnswer $sentence $why) (Limit $sentence $limit))))))
(= (lean-session:not-closed $why)
   (or (str:ends-with $why ": a term here has no loose index")
       (str:ends-with $why ": a name here needs a context that declares it")))
(= (lean-session:limit $why) (lean-session:limit-among $why (lean-session:limits)))
(= (lean-session:limits)
   (("the budget is too small" budget) ("out of memory" memory) ("memory ran out" memory)
    ("a term nests deeper than the stack that can be had" depth)
    ("one step goes through more terms than it may" size)))
(= (lean-session:limit-among $why $limits)
   (case $limits
     ((() none)
      ((cons ($text $name) $more)
       (if (< (str:find-index $text $why) 0) (lean-session:limit-among $why $more) $name)))))

(= (statement:tell Session $sentence)
   (case $sentence
     (((begin) (lean-session:begin))
      ((terms $table $first $entries)
       (let* (($s (get-state &lean-session:session))
              ($answer (tcalc:terms $s $table $first $entries)))
         (case $answer
           (((Error $_call $why) (lean-session:not-taken (terms $table $first) $why)) ($_ true)))))
      ; What is asked and admitted is published, and nothing else.
      ((publish $c $m)
       (let* (($_number (lean-session:number)) ($s (get-state &lean-session:session))
              ($answer (tcalc:fire $s said (publish $c $m))))
         (lean-session:asked $sentence $answer)))
      ((also $m)
       (let* (($_number (lean-session:number)) ($s (get-state &lean-session:session))
              ($answer (tcalc:ask $s said (admitted ("Open") $m))))
         (lean-session:asked $sentence $answer)))
      ((assumes $c) (lean-session:note &lean-session:axioms $c))
      ((aside $c) (lean-session:note &lean-session:aside $c))
      ((hint $line) (lean-session:hint $sentence $line)))))
; The program of a session is the definition, how a session works with it (what is published, and
; what is kept of it), and the budget.
(= (lean-session:begin)
   (let* (($_next (change-state! &lean-session:next 0))
          ($_old (remove-atom &lean-session:entries (Entry $_n $_form))))
     (case (lean-session:open)
       (((NoText $why) (lean-session:stop (NoProgram $why)))
        ((Error $_call $why) (lean-session:stop (NoProgram $why)))
        ($session (change-state! &lean-session:session $session))))))
(= (lean-session:open)
   (case (get-state &lean-session:program)
     (((NoText $why) (NoText $why))
      ($definition
       (let* (($path (str:concat (system:runtime-root) "/lib/lean_session.tcalc"))
              ($rules (fs:read-text $path)) ($n (get-state &lean-session:budget))
              ($budget (repr (budget $n))) ($text (str:join "\n" ($definition $rules $budget))))
         (tcalc:open $text ""))))))
(= (lean-session:number)
   (let* (($n (get-state &lean-session:asked)) ($line (get-state &statement:line))
          ($_shown (if (get-state &lean-session:shows) (println! (Asking $n $line)) true)))
     (change-state! &lean-session:asked (+ $n 1))))
; How the question ended. The evidence is not asked for: a term that is shared would be written out
; there at every place where it stands.
(= (lean-session:asked $sentence $answer)
   (case $answer
     (((Error $_call $why) (lean-session:not-taken $sentence $why))
      ((cons $_operation (cons $end $_terms))
       (case $end
         ((published true) (answered true)
          (incomplete (lean-session:stop (Limit $sentence budget)))
          ($_ (statement:refuse (NotAdmitted $sentence $end)))))))))
(= (lean-session:note $list (of in $c))
   (let* (($name (statement:spelled $c)) ($names (get-state $list)) ($all (cons $name $names)))
     (change-state! $list $all)))
; A hint is taken as it is told, without a question, because it claims nothing. So it can only be
; one of these judgments, by which the definition says what is tried first.
(= (lean-session:hint $sentence $line)
   (let* (((cons $family $_parts) $line)
          (true (is-member $family (height suggested serves compares equates loops chooses sample
                                    witness)))
          ($n (get-state &lean-session:hints)) ($_next (change-state! &lean-session:hints (+ $n 1)))
          ($s (get-state &lean-session:session)) ($label (hint $n))
          ($answer (tcalc:given $s $label $line)))
     (case $answer
       (((Error $_call $why) (lean-session:not-taken $sentence $why)) ($_ true)))))

; What a type is when it is computed. The question is asked under the level parameters and the
; variables with their types.
(= (statement:computed Session $question $levels $variables)
   (let* (($_k (change-state! &lean-session:computed (+ 1 (get-state &lean-session:computed))))
          ($bound (lean-session:levels $levels (lean-session:variables $variables)))
          ($context (cons context $bound)))
     (case $question
       (((Telescope $a)
         (let* ((($type $_universe) (lean-session:answer $context (telescope $a)))
                (($places $level) (lean-session:answer $context (counted $type)))
                ($count (lean-session:count $places)))
           (Arity $type $count $level)))
        ((Fields $a)
         (let ($type $_universe) (lean-session:answer $context (displayed $a)) (Type $type)))))))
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
; The parts of the only answer to a question; without one there is no result.
(= (lean-session:answer $context $judgment)
   (let* (($s (get-state &lean-session:session)) ($question (sequent $context $judgment)))
     (case (tcalc:ask $s asked $question)
       (((cons asked (cons answered (cons (cons terms (cons asked (cons $first $entries)))
           (cons $parts ()))))
         (let $_kept (lean-session:keep $entries $first) (lean-session:parts $parts)))
        ((cons asked (cons incomplete $_more)) (lean-session:stop (Limit $judgment budget)))
        ((Error $_call $why)
         (if (lean-session:not-closed $why) (empty) (lean-session:not-taken $judgment $why)))
        ($_ (empty))))))
(= (lean-session:parts $parts)
   (case $parts
     ((() ())
      ((cons (of $table $n) $more) (cons (of $table $n) (lean-session:parts $more)))
      ((cons $n $more) (cons (of asked $n) (lean-session:parts $more))))))
; New entries of the table asked: the number of the first one.
(= (lean-session:enter $entries)
   (let* (($s (get-state &lean-session:session)) ($first (get-state &lean-session:next)))
     (case (tcalc:terms $s asked $first $entries)
       (((Error $_call $why) (lean-session:not-taken (terms asked $first) $why))
        ($_ (let $_kept (lean-session:keep $entries $first) $first))))))
(= (lean-session:keep $entries $n)
   (case $entries
     ((() (change-state! &lean-session:next $n))
      ((cons $e $more)
       (let $_kept (add-atom &lean-session:entries (Entry $n $e))
         (lean-session:keep $more (+ $n 1)))))))
; How many places come before this one. The reader's table place has the place K as its entry K.
(= (lean-session:count $place)
   (case $place
     (((of place $k) $k)
      ((of asked $n)
       (case (match &lean-session:entries (Entry $n $e) $e)
         (((app "," $_next $m) (+ 1 (lean-session:count-from $m))) ((app "," $_first) 0)))))))
(= (lean-session:count-from $m)
   (case $m
     (((of $table $n) (lean-session:count (of $table $n)))
      ($n (lean-session:count (of asked $n))))))
