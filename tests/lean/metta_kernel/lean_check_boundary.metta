; The verdict on a file depends on its lines and on what a source says, and on nothing else.
; The driver and the kernel are loaded here, and nothing that searches. Every file is asked
; for in the same process, so each has to begin with nothing.
!(import! &self "../../../lib/lean_check.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)

; A source that says these things, one after the other.
(= (witness:next (Says (cons $witness $more)) $_goal) (Next $witness (Says $more)))

(= (decided $title $lines $says $verdict)
   (verdict $title (== (collapse (check:verdict $lines (Says $says))) ($verdict))))

!(answers "a nonfinite number cannot cause a failed arithmetic operation"
  (collapse (catch (kernel:do Ground (check:decoded "{\"ie\":1e1000,\"sort\":0}")))) false)

!(answers "a resource exception is a failed evaluation"
  (collapse (check:outcome (quote ((Error (resource_error stack) PrivateContext)))))
  (Failed (Resource stack)))
!(answers "a host exception keeps its public diagnostic"
  (collapse (check:outcome (quote ((Error Query BadOperation))))) (Failed BadOperation))
!(answers "a missing evaluator answer remains a failure"
  (collapse (check:outcome ())) (Failed Undecided))
!(answers "an unfinished search retains its declaration"
  (collapse (check:outcome (quote ((Unproved 3 "def" ("x")))))) (Unproved 3 "def" ("x")))

; ---- A file with one definition, X : Type := Prop, and its proof.
(= (meta) "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}")
(= (with-meta $first) (cons $first (cdr-atom (small-file))))
(= (small-file)
   ((meta)
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X\"}}"
    "{\"il\":1,\"succ\":0}"
    "{\"ie\":0,\"sort\":0}"
    "{\"ie\":1,\"sort\":1}"
    (the-definition 1)))
(= (the-definition $n)
   (index-atom ("{\"def\":{\"all\":[1],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":1,\"value\":0}}"
                "{\"def\":{\"all\":[2],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":1,\"value\":0}}")
               (- $n 1)))
; Two lines, Type : Type 1 for its type and Prop : Type for its value.
(= (proof) ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Proof 0 1 ())))
!(decided "a definition" (small-file) (proof) (Verified 1))
(= (wrong-definition)
   "{\"def\":{\"all\":[1],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":0}}")
(= (wrong-file)
   ((meta) "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X\"}}" "{\"il\":1,\"succ\":0}"
    "{\"ie\":0,\"sort\":0}" "{\"ie\":1,\"sort\":1}" (wrong-definition)))
!(decided "the sort mismatch with no candidate" (wrong-file) () (Invalid 0 (wrong-definition)))
!(decided "the same contradiction with a stale candidate"
   (wrong-file) (proof) (Invalid 0 (wrong-definition)))

; ---- Every file begins with nothing: the same file again, and a file that uses what is only
; in the one before.
!(decided "the same file again" (small-file) (proof) (Verified 1))
!(decided "a name, a level and terms of the file before" ((meta) (the-definition 1)) (proof) (Invalid 0 (the-definition 1)))
!(decided "and the file once more" (small-file) (proof) (Verified 1))
; Something in every space and every cell, and then a start.
(= (fill)
   (let* (($_a (add-atom &kernel:pairs (Pair 5 5 5))) ($_b (add-atom &kernel:nodes (Node Nat 5 0 5)))
          ($_c (add-atom &kernel:terms (Term 5 (Nat 5) (Marks 0 0 false false))))
          ($_d (add-atom &kernel:images (Image 5 0 5 5))) ($_e (add-atom &kernel:lines (Line 5 () 5 5 5)))
          ($_f (add-atom &kernel:constants (Constant 5 () 5)))
          ($_g (add-atom &kernel:equations (Equation 5 0 () 5 5 5)))
          ($_h (add-atom &kernel:inductives (Inductive 5 (Says (5) 0 0 0 false false) ())))
          ($_i (add-atom &kernel:assumptions (Assumption 5)))
          ($_j (add-atom &kernel:licences (Licence 5 add None ())))
          ($_k (add-atom &kernel:file (At "ie" 5 5))) ($_l (add-atom &kernel:expanded (Expanded 5 5 5)))
          ($_hold (add-atom &kernel:holds (Hold 6 (App 5 5))))
          ($_view (add-atom &kernel:rendered (Rendered 6 0 7)))
          ($_m (change-state! &kernel:next 55)) ($_n (change-state! &kernel:line 55))
          ($_o (change-state! &kernel:claims (5))) ($_p (change-state! &kernel:numbers true))
          ($_q (change-state! &kernel:asked Five)))
     true))
!(answers "what stands in the spaces at the start" (collapse (let* (($_f (fill)) ($_s (kernel:start))) (contents)))
  (() () () () () () () () () () ((At "in" 0 0) (At "il" 0 Zero)) () () ()))
!(answers "what stands in the cells" (collapse (cells)) (1 0 () false Nothing))

; ---- A source says steps, laws, and what settles the goal. All else ends the proof.
(= (unproved $title $says) (decided $title (small-file) $says (Unproved 0 "def" ("X"))))
(= (name-record $id $text)
   (Record (JsonObject ((JsonPair "in" $id) (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" $text))))))))
!(unproved "nothing is said" ())
!(unproved "a record of a name" (cons (name-record 7 "Y") (proof)))
!(unproved "a record at the end" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (name-record 7 "Y") (Proof 0 1 ())))
!(unproved "the end of the file" (cons End (proof)))
!(unproved "a new start" (cons (kernel:start-data) (proof)))
!(unproved "no message at all" (cons Accepted (proof)))
!(unproved "a verdict" ((Verified 1)))
!(unproved "a negative verdict" (Refuted))
!(unproved "a refutation with no evidence" ((Apart (Exact 0) (Exact 1))))
!(unproved "a goal" ((Proved (Says ()))))
!(unproved "a step of no rule" ((Step Trust) (Proof 0 1 ())))
!(unproved "a step without a line before it" ((Step (Symm 0)) (Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Proof 0 1 ())))
!(unproved "a proof by lines that are not there" ((Proof 0 1 ())))
!(unproved "a proof by the other line" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Proof 0 0 ())))
!(unproved "a proof without a line for the type" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Proof () 1 ())))
!(unproved "the types of a block" (cons (Types (0)) (proof)))
!(unproved "the fields of a block" (cons (Fields () ()) (proof)))
!(unproved "laws of no operation" (cons (Laws trust ()) (proof)))
!(unproved "a number that is no natural number" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Symm 0.0)) (Proof 0 1 ())))
!(unproved "a negative number" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Var -1 0)) (Proof 0 1 ())))
!(unproved "a text for a number" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Var "1" 0)) (Proof 0 1 ())))
!(unproved "a name for a number" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Successor one)) (Proof 0 1 ())))
!(unproved "a parameter without a number" ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Sort (Param u) (Param u))) (Proof 0 1 ())))
!(decided "more than is needed" (small-file) ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Symm 1)) (Proof 0 2 ()) (name-record 7 "Y") End)
  (Verified 1))
; A variable is everything at once, so no message has one.
(= (witness:next Anything $_goal) (Next $_x Anything))
(= (witness:next (Anywhere $k) $_goal)
   (if (== $k 0) (Next (Step (Sort (Succ Zero) (Succ Zero))) (Anywhere 1)) (Next (Proof 0 $_i ()) (Anywhere 2))))
(= (asked-of $title $source $verdict) (verdict $title (== (collapse (check:verdict (small-file) $source)) ($verdict))))
(= (no-proof) (Unproved 0 "def" ("X")))
!(asked-of "a variable" Anything (no-proof))
!(asked-of "a step with a variable" (Anywhere 0) (no-proof))
!(asked-of "a proof with a variable" (Anywhere 1) (no-proof))
; A source that has no answer, or more than one, or says something else.
(= (witness:next Silent $_goal) (empty))
(= (witness:next Double $_goal) (let (cons $first $more) (proof) (superpose ((Next $first (Says $more)) (Next $first Silent)))))
(= (witness:next Other $_goal) (Verified 1))
!(asked-of "no answer" Silent (no-proof))
!(asked-of "two answers" Double (no-proof))
!(asked-of "something else" Other (no-proof))
!(asked-of "no source" None (no-proof))
!(decided "after all this" (small-file) (proof) (Verified 1))

; A definition whose declared type is a function and no type, with the right line for its value.
(= (with-type-function)
   (append (cut-at 5 (small-file))
     ("{\"bvar\":0,\"ie\":2}" "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":1,\"type\":1}}"
      "{\"def\":{\"all\":[1],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":3,\"value\":0}}")))
(= (cut-at $n $xs) (if (== $n 0) () (let* (((cons $x $more) $xs) ($ys (cut-at (- $n 1) $more))) (cons $x $ys))))
!(decided "a lambda is never a type" (with-type-function)
  ((Step (Sort (Succ Zero) (Succ Zero))) (Step (Sort Zero Zero)) (Step (Sort (Succ (Succ Zero)) (Succ (Succ Zero)))) (Step (Var 0 0))
   (Step (Bind Lam 3 0 3)) (Proof 4 1 ())) (Invalid 0 (index-atom (with-type-function) 7)))

; ---- A header alone differs from missing data or unfinished records.
!(decided "no line" () (proof) (Invalid 0 End))
!(decided "only the first line" ((meta)) (proof) (Verified 0))
!(decided "only a new header" ("{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}") () (Verified 0))
!(decided "a malformed first line" ("{}") () (Invalid 0 "{}"))
!(decided "two headers cannot mean zero declarations" ((meta) (meta)) () (Invalid 0 (meta)))
!(decided "unreadable record after a header" ((meta) "{") (proof) (Invalid 0 "{"))
!(answers "a pending goal prevents an empty result"
  (collapse (let $_set (change-state! &kernel:asked Pending) (check:empty-export))) (Invalid 0 End))
!(answers "an assumption prevents an empty result"
  (collapse (let* (($_start (kernel:start)) ($_add (add-atom &kernel:assumptions (Assumption 5))))
              (check:empty-export))) (Invalid 0 End))
!(decided "the next header starts afresh" ((meta)) () (Verified 0))
!(decided "only names" ((meta) "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X\"}}") (proof) (Invalid 0 End))
!(decided "an empty line at the end" (append (small-file) ("")) (proof) (Invalid 1 ""))
!(decided "no JSON" (append (small-file) ("{\"in\":")) (proof) (Invalid 1 "{\"in\":"))
!(decided "a number that is none" (append (small-file) ("{\"ie\":2.0,\"sort\":0}")) (proof) (Invalid 1 "{\"ie\":2.0,\"sort\":0}"))
!(answers "a positive number beyond floating range"
  (collapse (catch (check:verdict (append (small-file) ("{\"ie\":1e1000,\"sort\":0}")) (Says (proof))))) (Invalid 1 "{\"ie\":1e1000,\"sort\":0}"))
!(answers "a negative number beyond floating range"
  (collapse (catch (check:verdict (append (small-file) ("{\"ie\":-1e1000,\"sort\":0}")) (Says (proof))))) (Invalid 1 "{\"ie\":-1e1000,\"sort\":0}"))
!(decided "a text for a number" (append (small-file) ("{\"ie\":\"2\",\"sort\":0}")) (proof) (Invalid 1 "{\"ie\":\"2\",\"sort\":0}"))
!(decided "a number of a term twice" (append (small-file) ("{\"ie\":1,\"sort\":1}")) (proof) (Invalid 1 "{\"ie\":1,\"sort\":1}"))
!(decided "the definition twice" (append (small-file) ((the-definition 1))) (append (proof) ((Proof 0 1 ())))
  (Invalid 1 (the-definition 1)))
!(decided "a duplicate needs no second witness" (append (small-file) ((the-definition 1))) (proof)
  (Invalid 1 (the-definition 1)))
!(decided "another line that cannot be read" ((meta) "[]") (proof) (Invalid 0 "[]"))

; The first line and what it says twice.
(= (version $format) (str:concat "{\"meta\":{\"format\":" (str:concat $format "}}")))
(= (with-version $title $first $verdict) (decided $title (with-meta $first) (proof) $verdict))
!(with-version "another version" (version "{\"version\":\"9.9.9\"}") (Invalid 0 (version "{\"version\":\"9.9.9\"}")))
!(with-version "of two versions the first" (version "{\"version\":\"3.1.0\",\"version\":\"9.9.9\"}") (Verified 1))
!(with-version "and not the second" (version "{\"version\":\"9.9.9\",\"version\":\"3.1.0\"}")
  (Invalid 0 (version "{\"version\":\"9.9.9\",\"version\":\"3.1.0\"}")))
!(with-version "of two formats the first" (version "{\"version\":\"3.1.0\"},\"format\":{\"version\":\"9.9.9\"}") (Verified 1))
!(with-version "no first line" "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Y\"}}" (Invalid 0 "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Y\"}}"))
!(decided "the first line twice" (cons (meta) (small-file)) (proof) (Invalid 0 (meta)))
!(decided "the first line at the end" (append (small-file) ((meta))) (proof) (Invalid 1 (meta)))

; ---- Files on the disk, with what a search said before.
(= (folder) (str:concat (system:entry-directory) "/data/"))
(= (file $name) (str:concat (folder) $name))
(= (replayed $title $export $witnesses $verdict)
   (verdict $title (== (collapse (check:replay (file $export) (file $witnesses))) ($verdict))))
!(replayed "eight declarations" "small.ndjson" "small.witnesses" (Verified 8))
!(replayed "axioms of the library and the quotient" "axioms.ndjson" "axioms.witnesses" (Verified 13))
!(replayed "again" "small.ndjson" "small.witnesses" (Verified 8))
!(replayed "choice" "choice.ndjson" "choice.witnesses" (Verified 2))
!(replayed "equal propositions" "propext.ndjson" "propext.witnesses" (Verified 3))
; The same files with another name for the constructor that the axiom speaks of, and the same
; witnesses. Such an axiom is none of the library's, though it has its name.
(= (renamed $lines)
   (case $lines ((() ()) ((cons $line $more) (let* (($new (str:join "\"intro2\"" (str:split "\"intro\"" $line))) ($rest (renamed $more))) (cons $new $rest))))))
(= (replayed-renamed $title $name $count)
   (let* (((Lines $lines) (check:file (file (str:concat $name ".ndjson")))) ((Lines $said) (check:file (file (str:concat $name ".witnesses"))))
          ($_w (remove-atom &check:written (Line $_i $_t))) ($_all (check:write &check:written 0 $said)) ($new (renamed $lines))
          ($verdict (Invalid $count (index-atom $new (- (size-atom $new) 1)))))
     (verdict $title (and (not (== $new $lines)) (== (collapse (check:verdict $new (Written 0))) ($verdict))))))
!(replayed-renamed "choice about another type" "choice" 1)
!(replayed-renamed "propositions equal by another equivalence" "propext" 2)
!(replayed "the witnesses of another file" "small.ndjson" "axioms.witnesses" (Unproved 0 "inductive" ("Two")))
(= (unread $title $export $witnesses $which)
   (verdict $title
     (case (check:replay (file $export) (file $witnesses))
       (((Invalid 0 (Unread $path $_why)) (== $path (file $which))) ($_ false)))))
!(unread "no file" "none.ndjson" "small.witnesses" "none.ndjson")
!(unread "a folder" "." "small.witnesses" ".")
!(unread "no witnesses" "small.ndjson" "none.witnesses" "none.witnesses")

; A record of the quotient that is said twice. The quotient is one declaration.
(= (with-line-twice $kind)
   (let (Lines $lines) (check:file (file "axioms.ndjson")) (twice (str:concat "{\"quot\":{\"kind\":\"" (str:concat $kind "\"")) $lines)))
(= (twice $start $lines)
   (case $lines
     ((() ())
      ((cons $line $more)
       (if (str:starts-with $line $start) (cons $line $lines) (let $rest (twice $start $more) (cons $line $rest)))))))
(= (the-line $start $lines)
   (let (cons $line $more) $lines (if (str:starts-with $line $start) $line (the-line $start $more))))
(= (quotient-twice $kind $n)
   (let* (($lines (with-line-twice $kind)) ($start (str:concat "{\"quot\":{\"kind\":\"" (str:concat $kind "\"")))
          ($_w (remove-atom &check:written (Line $_i $_t))) ((Lines $said) (check:file (file "axioms.witnesses")))
          ($_all (check:write &check:written 0 $said)) ($line (the-line $start $lines)))
     (verdict (two $kind) (== (collapse (check:verdict $lines (Written 0))) ((Invalid $n $line))))))
!(quotient-twice "type" 8)
!(quotient-twice "ctor" 8)
!(quotient-twice "lift" 8)
!(quotient-twice "ind" 8)
!(summary boundary)
