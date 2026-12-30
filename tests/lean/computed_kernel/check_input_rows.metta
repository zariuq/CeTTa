; Exercise every possible declaration boundary, even in a short file.
; Compare outcomes, questions, assumptions and exclusions exactly.
!(import! &self "../../../lib/lean_session.metta")
!(import! &self system)
!(bind! &rows:program (new-state ""))
!(let (cons $arg $_args) (system:args)
   (change-state! &rows:program (checker:definition (str:concat $arg ""))))
!(lean-session:use-reader "json")
!(change-state! &statement:interval 1)
(= (rows:one $on $file)
   (let $_switch (change-state! &statement:index-input $on)
     (lean-session:check-by Session (get-state &rows:program) (File $file))))
(= (rows:same $file)
   (let* (($plain (rows:one false $file)) ($packed (rows:one true $file)))
     (case $packed
       (((Checked (Stated $_n) $_asked $_computed $_a $_s)
         (and (> (get-state &statement:cut-at) 1) (== $plain $packed)))
        ($_ $packed)))))
!(test (rows:same "files/recursors-older.ndjson") true)
!(test (rows:same "files/recursors.ndjson") true)
!(test (rows:same "files/text.ndjson") true)
!(test (rows:same "files/bytes.ndjson") true)
!(test (rows:same "files/universes.ndjson") true)
!(test (rows:same "files/witnesses.ndjson") true)
; A failed optional row lookup cannot pass for a logical refusal.
(= (statement:tell Broken $sentence)
   (let true (statement:tell Session $sentence)
     (case $sentence
       (((publish $_c $_m)
         (let* (($_bad (change-state! &statement:rows (get-state &checker:session)))
                ($_ignored (collapse (statement:read-row 10000000))))
           true))
        ($_ true)))))
!(test (let* (($file "files/theorems.ndjson")
              ((Checked $v $_n $_m $_a $_s)
                (lean-session:check-by Broken (get-state &rows:program) (File $file))))
         (case $v (((Unread $file (InputRows $_line)) true) ($_ $v))))
       true)
!(test (rows:same "files/theorems.ndjson") true)

; A pure identity with a different wire label. The optional profile
; actually checks the term. Giving it the wrong type or introducing a
; constant separates the three outcomes.
(= (core:identity $option $type $more)
   (let* (($_flag (change-state! &statement:portable-core $option))
          ($start ("{\"meta\":{\"format\":{\"version\":\"5.0.0\"}}}"
                   "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"identity\"}}"
                   "{\"ie\":0,\"sort\":0}" "{\"ie\":1,\"bvar\":0}"
                   "{\"ie\":2,\"forallE\":{\"binderInfo\":\"default\",\"name\":0,\"type\":0,\"body\":0}}"
                   "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"name\":0,\"type\":0,\"body\":1}}"))
          ($decl (str:join "" ("{\"def\":{\"name\":1,\"all\":[1],\"hints\":{\"regular\":1},"
                  "\"levelParams\":[],\"safety\":\"safe\",\"type\":" $type ",\"value\":3}}")))
          ($input (union-atom $start (cons $decl $more)))
          ((Checked $v (asked $n) $_m (axioms ()) (aside ()))
           (lean-session:check-by Session (get-state &rows:program) (Lines $input))))
     (case $v
       (((Invalid $_k $line $_why) (Invalid $line))
        ($_ ($v (> $n 0)))))))
!(test (core:identity false "2" ()) ((Undecided 0 1 ExportVersion) false))
!(test (core:identity true "2" ()) ((Stated 1) true))
!(test (core:identity true "0" ()) (Invalid 7))
!(test (core:identity true "2" ("{\"ie\":4,\"const\":{\"name\":1,\"us\":[]}}"))
       ((Undecided 1 8 ExportVersion) true))
; An unsupported record cannot hide a second header.
!(test (core:identity true "2" ("{\"ie\":4,\"const\":{\"name\":1,\"us\":[]}}"
                               "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"))
       (Invalid 9))
