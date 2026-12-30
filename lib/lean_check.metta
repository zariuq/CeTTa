; Check an export of Lean. The file is read here, line by line: the kernel hears every record
; and says what a declaration asks to be proved. The proofs come from a source that is not
; trusted, and the kernel decides. This file, the kernel and its two tables are all that is
; trusted, besides the evaluator and what it offers for files, JSON and numerals.
!(import! &self "lean_kernel.metta")
!(import! &self str)
!(import! &self json)
!(import! &self fs)
!(import! &self system)

; ---- The protocol. These equations work on decoded records only: a file is the list of its
; lines, (check:decoded LINE) is the data of a line, and (check:as-record DATA) what the
; kernel hears of it. A source says what it likes:
;   (witness:next SOURCE GOAL)   (Next W REST): W is the next that it says to prove GOAL, and
;                                REST is the source after that
; It is heard only as a step, as laws, or as what settles the goal. The records, and the end
; of the file, are never taken from it.
;
; There is one verdict on every file:
;   (Verified N)                    the kernel accepted its declarations, N of them
;   (Verified N (Assuming NAMES))   the same, with these axioms, which are none of the library's
;   (Declined N (AxiomPolicy NAME)) the next axiom is well formed and excluded by the request
;   (Declined N (Conversion WHY))   the requested release policy excludes an observation
;                                   and leaves this declaration undecided
;   (Unproved N KIND NAME)          N declarations were accepted, and this one is not proved
;   (Invalid N LINE)                N declarations were accepted, and LINE is malformed or
;                                   contradicts the admitted context. End marks an incomplete file.
; Only the first two say that something is verified, and they are said after the last line.
(= (check:verdict $lines $source) (check:with-policy "open" $lines $source))
(= (check:with-policy $policy $lines $source)
   (let $_ (kernel:start)
     (if (case (kernel:axiom-policy $policy) (("open" true) ("standard" true) ("sealed" true) ($_ false)))
         (case $lines
           (((cons $line $more)
             (case (collapse (check:header (check:decoded $line)))
               (((cons true ()) (if (== $more ()) (check:empty-export) (check:lines $policy $more 0 $source)))
                ($_ (Invalid 0 $line)))))
            (() (Invalid 0 End))))
         (Failed UnknownPolicy))))

; An exporter can select no declarations. Only a complete header
; followed immediately by the end of the file can take this path.
; The kernel must have no pending goal and no assumptions.
(= (check:empty-export)
   (case (collapse (kernel:hear End))
     (((cons (Assuming ()) ()) (Verified 0)) ($_ (Invalid 0 End)))))

(= (check:header $header)
   (let (JsonObject ((JsonPair "meta" (JsonObject $meta)))) $header
     (kernel:select-format (check:version $header) $meta)))

; The first line says in which version of the format the file is written. Of a key that is
; given twice here, the first counts.
(= (check:version (JsonObject ((JsonPair "meta" $meta))))
   (check:first (check:first $meta "format") "version"))
(= (check:first (JsonObject $pairs) $key)
   (let (cons $x $_others) (kernel:values $pairs $key) $x))

; The lines that are left, after N declarations.
(= (check:lines $policy $lines $n $source)
   (case $lines
     ((() (check:end $n))
      ((cons $line $more)
       (case (collapse (kernel:hear-with $policy (Record (check:as-record (check:decoded $line)))))
         (((cons Stored ()) (check:lines $policy $more $n $source))
          ((cons $goal ())
           (case (collapse (check:proof $policy $goal $source))
             (((cons (Proved $rest) ()) (check:lines $policy $more (+ $n 1) $rest))
              ((cons Refuted ()) (Invalid $n $line))
              ((cons (Barred $c) ()) (Declined $n (AxiomPolicy (check:spelled $c))))
              ((cons (Restricted $why) ()) (Declined $n (Conversion $why)))
              ($_ (case (collapse (kernel:conflict $goal))
                    (((cons true ()) (Invalid $n $line))
                     ($_ (Unproved $n (check:kind $goal) (check:name $goal)))))))))
          ($_ (Invalid $n $line))))))))

(= (check:end $n)
   (if (== $n 0) (Invalid 0 End)
       (case (collapse (kernel:hear End))
         (((cons (Assuming ()) ()) (Verified $n))
          ((cons (Assuming $cs) ())
           (let $names (check:spelled-all $cs) (Verified $n (Assuming $names))))
          ($_ (Invalid $n End))))))

; The source speaks until nothing is left to be proved.
(= (check:proof $policy $goal $source)
   (if (== $goal Accepted) (Proved $source)
       (let* (((Next $witness $rest) (kernel:only (collapse (witness:next $source $goal))))
              ($left (check:after $policy $witness $goal)))
         (case $left
           ((Refuted Refuted)
            ((Barred $c) (Barred $c))
            ((Restricted $why) (Restricted $why))
            ($_ (check:proof $policy $left $rest)))))))

; What is left to be proved of GOAL after WITNESS. Nothing else is said to the kernel.
; An intermediate message must issue exactly one line. Settle the
; response here so that reading the next line cannot backtrack into
; the arithmetic or the bindings of an earlier one.
(= (check:after $policy $witness $goal)
   (case $witness
     (((Step $_step)
       (let $line (kernel:only (collapse (kernel:hear-with $policy $witness)))
         (case $line (((Restricted $why) (Restricted $why)) ($_ $goal)))))
      ((Laws $_name $_roles) (let (cons $_licence ()) (collapse (kernel:hear-with $policy $witness)) $goal))
      ((Types $_lines) (kernel:hear-with $policy $witness))
      ((Fields $_constructors $_containers) (kernel:hear-with $policy $witness))
      ((Apart $_left $_right) (kernel:hear-with $policy $witness))
      ((Proof $_type $_value $_lets) (kernel:hear-with $policy $witness)))))

; What a goal is about.
(= (check:kind $goal)
   (case $goal
     (((Value $kind $_constant $_e $_claims) $kind)
      ((Axiom $_constant $_claims) "axiom")
      ($_ "inductive"))))
(= (check:name $goal)
   (case $goal
     (((Value $_kind (Constant $c $_ps $_t) $_e $_claims) (check:spelled $c))
      ((Axiom (Constant $c $_ps $_t) $_claims) (check:spelled $c))
      ((Families (cons (Type $c $_constant $_ks $_says) $_types) $_records $_recs $_claims)
       (check:spelled $c))
      ($_ ()))))

; A name as the list of its components.
(= (check:spelled $c)
   (if (== $c 0) ()
       (let (cons (Pair $prefix $part) ())
            (collapse (match &kernel:pairs (Pair $a $b $c) (Pair $a $b)))
         (kernel:append (check:spelled $prefix) (cons $part ())))))
(= (check:spelled-all $cs)
   (case $cs
     ((() ())
      ((cons $c $more)
       (let* (($name (check:spelled $c)) ($names (check:spelled-all $more)))
         (cons $name $names))))))

; ---- A record as the kernel reads it. Numerals are numbers and strings are lists of code
; points. What says nothing to the kernel, like the names and kinds of binders, the hints and
; the data of other tools, is checked here and left out.
(= (check:as-record (JsonObject $pairs))
   (let $read (check:payloads $pairs) (JsonObject $read)))
(= (check:payloads $pairs)
   (case $pairs
     ((() ())
      ((cons (JsonPair $tag $x) $more)
       (let* (($y (check:payload $tag $x)) ($ys (check:payloads $more)))
         (cons (JsonPair $tag $y) $ys))))))

(= (check:payload $tag $x)
   (case $tag
     (("bvar" (if (check:is Index $x) $x (empty)))
      ("natVal" (check:numeral $x))
      ("strVal" (check:code-points $x))
      ("byteArrayVal" (let true (kernel:do Text $x) (check:code-points $x)))
      ("lam" (check:binder $x))
      ("forallE" (check:binder $x))
      ("letE" (check:without "name" Name (check:without "nondep" Truth $x)))
      ("mdata" (check:without "data" Data $x))
      ("def" (check:without "all" Names (check:without "hints" Hints $x)))
      ("thm" (check:without "all" Names $x))
      ("opaque" (check:without "all" Names $x))
      ("quot" (if (check:is Quotient-levels (check:field $x "levelParams")) $x (empty)))
      ($_ $x))))
(= (check:binder $x) (check:without "name" Name (check:without "binderInfo" Binder $x)))

(= (check:field (JsonObject $pairs) $key) (kernel:only (kernel:values $pairs $key)))

; X without its one value for KEY, which is as TEST says.
(= (check:without $key $test $x)
   (let* ((true (check:is $test (check:field $x $key))) ((JsonObject $pairs) $x)
          ($others (check:others $pairs $key)))
     (JsonObject $others)))
(= (check:others $pairs $key)
   (case $pairs
     ((() ())
      ((cons (JsonPair $key $_x) $more) (check:others $more $key))
      ((cons $pair $more) (let $others (check:others $more $key) (cons $pair $others))))))

(= (check:is $test $x)
   (case $test
     ((Name (case (collapse (kernel:at "in" $x)) (((cons $_name ()) true) ($_ false))))
      (Names (case $x (((JsonArray $ids) (check:all Name $ids)) ($_ false))))
      (Natural (kernel:do Natural $x))
      (Index (if (check:is Natural $x) (< $x 1048576) false))
      (Truth (if (== $x true) true (== $x false)))
      (Data (case $x (((JsonObject $_pairs) true) ($_ false))))
      (Binder (kernel:some (Is $x) ("default" "implicit" "strictImplicit" "instImplicit")))
      (Hints (case $x (((JsonObject ((JsonPair "regular" $n))) (check:is Natural $n))
                       ($_ (kernel:some (Is $x) ("opaque" "abbrev"))))))
      (Quotient-levels (check:are-called ("u" "v") $x)))))
(= (check:all $test $xs)
   (case $xs
     ((() true) ((cons $x $more) (if (check:is $test $x) (check:all $test $more) false)))))

; The parameters of the quotient are called u, or u and v.
(= (check:are-called $texts $x)
   (case $x
     (((JsonArray (cons $i ())) (check:is-called $i (index-atom $texts 0)))
      ((JsonArray (cons $i (cons $j ())))
       (if (check:is-called $i (index-atom $texts 0)) (check:is-called $j (index-atom $texts 1))
           false))
      ($_ false))))
(= (check:is-called $id $text) (== (kernel:at "in" $id) (kernel:name (cons $text ()))))

; ---- The world outside. The data of a line: its text is JSON. Numerals are texts of digits,
; and strings are read by their code points.
(= (check:decoded $line) (json:parse $line))
(= (check:numeral $text) (let true (str:is-all-in digit $text) (str:string->number $text)))
(= (check:code-points $text) (union-atom () (str:codepoint-values $text)))

; What a source said before can be written down, one thing on each line. The source
; (Written I) says it again from line I on, and nothing that searches is needed. The lines are
; kept as (Line I TEXT).
(= (witness:next (Written $i) $_goal)
   (let* (((cons $text ()) (collapse (match &check:written (Line $i $x) $x)))
          ((cons $witness ()) (collapse (catch (parse $text)))) ($next (+ $i 1)))
     (Next $witness (Written $next))))

; The verdict on a file with witnesses that are written in another. If one of them cannot be
; read to its end, then nothing of it is, and the verdict is (Failed (Unread PATH WHY)).
(= (check:replay $export $witnesses) (check:replay-with "open" $export $witnesses))
(= (check:replay-with $policy $export $witnesses)
   (case (Pair (check:file $export) (check:file $witnesses))
     (((Pair (Lines $lines) (Lines $said))
       (let* (($_none (remove-atom &check:written (Line $_i $_text)))
              ($_all (check:write &check:written 0 $said)))
         (check:with-policy $policy $lines (Written 0))))
      ((Pair (Lines $_lines) $unread) (Failed $unread))
      ((Pair $unread $_said) (Failed $unread)))))
(= (check:file $path)
   (case (fs:read-lines $path)
     (((Error $_call $why) (Unread $path $why)) ($lines (Lines $lines)))))
(= (check:write $space $i $lines)
   (case $lines
     ((() true)
      ((cons $line $more)
       (let $_line (add-atom $space (Line $i $line)) (check:write $space (+ $i 1) $more))))))

; The whole program: say the verdict on one line with control characters escaped, and leave with
; 0 for verification, 1 for invalid declarations and 2 for a policy decline or an open goal. If the evaluator
; stops at a fault, then there is no verdict on any part of the file: that is (Failed WHY), and the
; program leaves with 3.
(= (check:main $export $witnesses) (check:main-with "open" $export $witnesses))
(= (check:main-with $policy $export $witnesses)
   (check:say (collapse (catch (check:replay-with $policy $export $witnesses)))))
; Report a resource exception without printing the host's execution
; context. The search allowance has its own diagnostic on Unproved.
(= (check:outcome $found)
   (case $found
     (((cons (Error (resource_error $limit) $_context) ()) (Failed (Resource $limit)))
      ((cons (Error $call $why) ())
       (case (collapse (get-metatype $call))
         ((() (Failed (Evaluator (repr $call))))
          ($_ (Failed $why)))))
      ((cons (Error $_what) ()) (Failed Evaluation))
      ((cons $one ()) $one)
      ($_ (Failed Undecided)))))

(= (check:say $found)
   (let* (($verdict (check:outcome $found))
          ($_said (println! (check:safe $verdict)))
          ($status (case $verdict
                     (((Verified $_n) 0) ((Verified $_n $_assuming) 0) ((Invalid $_n $_line) 1)
                      ((Unproved $_n $_kind $_name) 2) ((Declined $_n $_why) 2) ($_ 3)))))
     (system:exit $status)))

; Escape C0 (0..31), DEL/C1 (127..159), Unicode line/paragraph separators (U+2028, U+2029),
; and Unicode 15.1 General Category Cf format characters (U+00AD, U+200B..U+200F,
; U+202A..U+202E, U+2060..U+206F, U+FEFF, ..., U+E0001, U+E0020..U+E007F) so every
; verdict prints as one visible line. Invalid UTF-8 and lone surrogates print as InvalidUtf8.
(= (check:safe $x)
   (case (get-metatype $x)
     ((Grounded (if (== (get-type $x) String) (check:safe-text $x) $x))
      (Expression
       (case $x
         ((() ())
          ((InvalidUtf8 $_line) InvalidUtf8)
          ((cons $head $more)
           (let* (($a (check:safe $head)) ($b (check:safe $more))) (cons $a $b))))))
      ($_ $x))))
(= (check:safe-text $text)
   (case (collapse (catch (str:is-all-in print $text)))
     (((cons true ()) $text)
      ((cons (Error $_call $_why) ()) InvalidUtf8)
      ($_ (case (collapse (catch (check:code-points $text)))
            (((cons (Error $_call $_why) ()) InvalidUtf8)
             ((cons $codes ())
              (case (collapse (catch (str:from-codepoints (check:escape-codes $codes ()))))
                (((cons (Error $_call2 $_why2) ()) InvalidUtf8)
                 ((cons $escaped ()) $escaped))))))))))
(= (check:escape-codes $codes $acc)
   (case $codes
     ((() (reverse $acc))
      ((cons $c $more)
       (check:escape-codes $more
         (if (check:in-ranges $c (check:ranges)) (check:escape-code-rev $c $acc) (cons $c $acc)))))))
(= (check:ranges)
   ((0 31) (127 159) (173 173) (1536 1541) (1564 1564) (1757 1757) (1807 1807)
    (2192 2193) (2274 2274) (6158 6158) (8203 8207) (8232 8238) (8288 8292)
    (8294 8303) (65279 65279) (65529 65531) (69821 69821) (69837 69837)
    (78896 78911) (113824 113827) (119155 119162) (917505 917505) (917536 917631)))
(= (check:in-ranges $c $ranges)
   (case $ranges
     ((() false)
      ((cons ($lo $hi) $more)
       (if (<= $lo $c) (if (<= $c $hi) true (check:in-ranges $c $more)) false)))))
(= (check:hex-digit $n)
   (index-atom (48 49 50 51 52 53 54 55 56 57 97 98 99 100 101 102) $n))
(= (check:hex4-rev $c $acc)
   (cons (check:hex-digit (integer:and $c 15))
     (cons (check:hex-digit (integer:and (integer:shift-right $c 4) 15))
       (cons (check:hex-digit (integer:and (integer:shift-right $c 8) 15))
         (cons (check:hex-digit (integer:and (integer:shift-right $c 12) 15)) $acc)))))
(= (check:escape-code-rev $c $acc)
   (if (== (integer:shift-right $c 16) 0)
       (check:hex4-rev $c (cons 117 (cons 92 $acc)))
       (check:hex4-rev $c
         (cons (check:hex-digit (integer:and (integer:shift-right $c 16) 15))
           (cons (check:hex-digit (integer:and (integer:shift-right $c 20) 15))
             (cons 48 (cons 48 (cons 85 (cons 92 $acc)))))))))
