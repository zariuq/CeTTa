; Test individual messages independently of whole-file processing.
!(import! &self "../../../lib/lean_check.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)
!(answers "a negative integer is not natural" (collapse (check:is Natural -1)) false)
!(answers "an index has a lower bound" (collapse (check:is Index -1)) false)
!(answers "a floating-point number is not natural" (collapse (check:is Natural 0.0)) false)
!(answers "a string does not denote a natural" (collapse (check:is Natural "1")) false)
!(answers "a pair does not denote a natural" (collapse (check:is Natural (1 2))) false)
!(answers "the last index is allowed" (collapse (check:is Index 1048575)) true)
!(answers "past the last index" (collapse (check:is Index 1048576)) false)
!(answers "an integral hint can exceed the index bound"
  (collapse (check:is Hints (JsonObject ((JsonPair "regular" 1048576))))) true)
!(answers "a decimal hint is not an integer"
  (collapse (check:is Hints (JsonObject ((JsonPair "regular" 1.0))))) false)
!(refused "a refused step cannot keep a goal alive"
  (collapse (check:after "open" (Step (Var 0 42)) Pending)))
!(add-atom &check:written (Line 7 "(Step (Sort Zero Zero))"))
!(answers "a written witness consumes exactly one line"
  (collapse (witness:next (Written 7) Pending))
  (Next (Step (Sort Zero Zero)) (Written 8)))

; A checked mismatch is a terminal result of the driver, without any
; publication. Forged references and an asserted result cannot produce it.
(= (witness:next (Offer $message) $_goal) (Next $message Silent))
(= (install-type $name)
   (let* (($id (kernel:name ($name))) ($type (known (Sort (Succ Zero)))))
     (kernel:declare ((Constant $id () $type) (Inductive $id (Says ($id) 0 0 0 false false) ())))))
!(install-type "D")
!(install-type "E")
!(assume ("x") 0 (Const ("D") ()))
(= (candidate-mismatch $record)
   (let* (($d (typed () (Const ("D") ()))) ($e (typed () (Const ("E") ())))
          ($x (typed () (Const ("x") ())))
          ($goal (value-record "def" ("candidate") 0 (Const ("E") ()) (Const ("x") ())))
          ($witness (case $record
                      ((Actual (Apart (ResultType $x $d) (ClaimedType $e)))
                       (Stale (Apart (ResultType $x $e) (ClaimedType $d)))
                       ($_ $record))))
          ($answer (collapse (check:proof "open" $goal (Offer $witness))))
          ($goal (get-state &kernel:asked)) (true (kernel:do Fresh (kernel:name ("candidate"))))
          ($_reset (change-state! &kernel:asked Nothing)))
     $answer))
!(answers "a checked type mismatch ends a proof" (candidate-mismatch Actual) Refuted)
!(refused "the actual and declared types were interchanged" (candidate-mismatch Stale))
!(refused "the source cannot assert Refuted" (candidate-mismatch Refuted))
!(refused "the source cannot assert a refusal" (candidate-mismatch (Refused 1 End)))
; Control-character escaping keeps every printed verdict on one line across C0, DEL/C1, and LS/PS.
!(answers "NUL is escaped" (collapse (check:safe (str:from-codepoints (0)))) "\\u0000")
!(answers "unit separator 31 is escaped" (collapse (check:safe (str:from-codepoints (31)))) "\\u001f")
!(answers "space 32 is not escaped" (collapse (check:safe " ")) " ")
!(answers "tilde 126 is not escaped" (collapse (check:safe "~")) "~")
!(answers "DEL 127 is escaped" (collapse (check:safe (str:from-codepoints (127)))) "\\u007f")
!(answers "C1 NEL 133 is escaped" (collapse (check:safe (str:from-codepoints (133)))) "\\u0085")
!(answers "C1 APC 159 is escaped" (collapse (check:safe (str:from-codepoints (159)))) "\\u009f")
!(answers "NBSP 160 is not escaped" (collapse (check:safe (str:from-codepoints (160)))) (str:from-codepoints (160)))
!(answers "U+2027 is not escaped" (collapse (check:safe (str:from-codepoints (8231)))) (str:from-codepoints (8231)))
!(answers "U+2028 line separator is escaped" (collapse (check:safe (str:from-codepoints (8232)))) "\\u2028")
!(answers "U+2029 paragraph separator is escaped" (collapse (check:safe (str:from-codepoints (8233)))) "\\u2029")
!(answers "U+202A bidi LRE (Cf) is escaped" (collapse (check:safe (str:from-codepoints (8234)))) "\\u202a")
!(answers "U+202E bidi RLO (Cf) is escaped" (collapse (check:safe (str:from-codepoints (8238)))) "\\u202e")
!(answers "U+202F narrow NBSP is not escaped" (collapse (check:safe (str:from-codepoints (8239)))) (str:from-codepoints (8239)))
!(answers "U+00AD soft hyphen (Cf) is escaped" (collapse (check:safe (str:from-codepoints (173)))) "\\u00ad")
!(answers "U+200A hair space is not escaped" (collapse (check:safe (str:from-codepoints (8202)))) (str:from-codepoints (8202)))
!(answers "U+200B ZWSP (Cf) is escaped" (collapse (check:safe (str:from-codepoints (8203)))) "\\u200b")
!(answers "U+FEFF BOM (Cf) is escaped" (collapse (check:safe (str:from-codepoints (65279)))) "\\ufeff")
!(answers "U+110BD supplementary Cf is escaped" (collapse (check:safe (str:from-codepoints (69821)))) "\\U000110bd")
!(answers "U+E0020 tag space (Cf) is escaped" (collapse (check:safe (str:from-codepoints (917536)))) "\\U000e0020")
!(answers "U+E007F cancel tag (Cf) is escaped" (collapse (check:safe (str:from-codepoints (917631)))) "\\U000e007f")
!(answers "propext with trailing ZWSP is visible"
  (collapse (check:safe (str:concat "propext" (str:from-codepoints (8203))))) "propext\\u200b")
!(answers "high hex digit nibble is preserved" (collapse (check:safe (str:from-codepoints (10)))) "\\u000a")
!(answers "InvalidUtf8 marker collapses cleanly" (collapse (check:safe (Refused 0 (InvalidUtf8 2)))) (Refused 0 InvalidUtf8))
!(answers "axiom name with newline stays one line"
  (collapse (check:safe (Verified 2 (Assuming (((str:concat "absurd" (str:concat (str:from-codepoints (10)) "(Verified 8)"))))))))
  (Verified 2 (Assuming (("absurd\\u000a(Verified 8)")))))
!(answers "axiom name with quotes, parens, and newlines stays one line"
  (collapse (check:safe (Verified 2 (Assuming (((str:concat "absurd\")))" (str:concat (str:from-codepoints (10)) (str:concat "(Verified 8)" (str:concat (str:from-codepoints (10)) "((\""))))))))))
  (Verified 2 (Assuming (("absurd\")))\\u000a(Verified 8)\\u000a((\"")))))
!(answers "empty list and symbols pass through check:safe"
  (collapse (check:safe (Verified 1))) (Verified 1))
; Exercise the driver on its own. Legitimate serialized files supply
; unique lines and names, but a second local result is not a choice.
!(kernel:start)
!(refused "a proof source cannot supply the file terminator"
  (collapse (check:after "open" End Pending)))
!(add-atom &check:written (Line 99 "(Step (Sort Zero Zero))"))
!(add-atom &check:written (Line 99 "(Step (Sort Zero (Succ Zero)))"))
!(refused "two statements at one position are ambiguous"
  (collapse (witness:next (Written 99) Pending)))
!(add-atom &kernel:pairs (Pair 0 "first" 901))
!(answers "a unique component resolves"
  (collapse (check:spelled 901)) ("first"))
!(add-atom &kernel:pairs (Pair 0 "second" 901))
!(refused "two different names for one index are ambiguous"
  (collapse (check:spelled 901)))
!(answers "a checked step continues the same goal"
  (collapse (check:after "open" (Step (Sort Zero Zero)) Pending)) Pending)
!(refused "a refused licence cannot keep a goal alive"
  (collapse (check:after "open" (Laws "unknown" ()) Pending)))
!(refused "a failed successor to a valid line still stops the proof"
  (collapse (check:after "open" (Step (Sort Zero (Succ Zero))) Pending)))
!(summary messages)
