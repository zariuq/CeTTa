; What the declarations of a file of Lean rest on. Run it in its own directory.
;
; files/rests.ndjson is what Lean 4.38 exports of Rests.lean. Of its constants the same is said here
; as by Lean's command #print axioms, except of Rests.Alone.
!(import! &self "../../../lib/lean_axioms.metta")
(= (reads $name) (let $path (str:concat (str:concat "files/" $name) ".ndjson") (reads-file $path)))
; The files of the reader's own test.
(= (reads-another $name)
   (let $path (str:concat (str:concat "../statements/files/" $name) ".ndjson") (reads-file $path)))
(= (reads-file $path) (statement:file $path (Axioms Nobody)))
(= (rests $name) (let* (((Rests $name $axioms) (axioms:of $name))) $axioms))

!(test (reads "rests") (Stated 25))
; Without an axiom, by one, and by one that only another theorem uses.
!(test (axioms:of "Rests.nothing") (Rests "Rests.nothing" ()))
!(test (rests "Rests.directly") ("propext"))
!(test (rests "Rests.through_a_theorem") ("propext"))
; Several come in the order of the alphabet, each of them once.
!(test (rests "Rests.in_two_ways") ("Quot.sound" "propext"))
; The type of the constructor cites a theorem. So who cites the type, its constructor or its
; recursor rests on what the theorem rests on.
!(test (rests "Rests.Marked") ("propext"))
!(test (rests "Rests.Marked.mk") ("propext"))
!(test (rests "Rests.Marked.rec") ("propext"))
!(test (rests "Rests.through_a_type") ("propext"))
!(test (rests "Rests.through_a_constructor") ("propext"))
!(test (rests "Rests.through_a_recursor") ("propext"))
; An axiom rests on itself, and on what its type cites.
!(test (rests "propext") ("propext"))
!(test (rests "Rests.assumed") ("Rests.assumed" "propext"))
!(test (rests "Rests.from_both") ("Rests.assumed" "propext"))
; Types of one declaration are declared together or not at all, so they rest on the same. Lean's
; command looks at the constants one by one, and says that the first of these types needs no axiom.
!(test (rests "Rests.Other") ("propext"))
!(test (rests "Rests.Alone") ("propext"))
!(test (rests "Rests.Alone.rec") ("propext"))
; In another file the constructor of Box says in other words that its parameter is a proposition,
; and these cite the axiom p : P.
!(test (reads "words") (Stated 3))
!(test (rests "Box.mk") ("P" "p"))
!(test (rests "Box") ("P" "p"))

; What the file does not declare, though the name of its declarations begins like this.
!(test (reads "rests") (Stated 25))
!(test (axioms:of "Rests") (NotDeclared "Rests"))
!(test (axioms:of "Rests.everything") (NotDeclared "Rests.everything"))
!(test (axioms:of "directly") (NotDeclared "directly"))

; Another file: nothing of the first one is left.
!(test (reads-another "identity") (Stated 3))
!(test (axioms:of "Rests.directly") (NotDeclared "Rests.directly"))
!(test (axioms:of "P.7") (Rests "P.7" ("P")))

; A declaration marked unsafe is recorded but cannot license a later theorem.
(= (unsafe $line) (str:join "\"isUnsafe\":true" (str:split "\"isUnsafe\":false" $line)))
!(test (let* (($lines (fs:read-lines "../statements/files/identity.ndjson"))
              ($changed (collapse (let $line (superpose $lines) (unsafe $line)))))
         (statement:read $changed (Axioms Nobody)))
  (Invalid 2 24 (Undeclared 5)))
!(test (rests "P") ("P"))
!(test (axioms:of "P.7") (NotDeclared "P.7"))

; Two names that could be taken for one another, and the name without parts.
!(test (reads-another "names") (Stated 10))
!(test (axioms:of "a.b") (Rests "a.b" ("a.b")))
!(test (axioms:of "«a.b»") (Rests "«a.b»" ("«a.b»")))
!(test (axioms:of "") (Rests "" ("")))
; Each axiom of this file rests on itself and on nothing else.
!(test (let $answers (collapse (axioms:all))
         (collapse (let (Rests $name $axioms) (superpose $answers)
                     (if (== $axioms ($name)) (empty) (Rests $name $axioms)))))
  ())
!(test (let $answers (collapse (axioms:all)) (size-atom $answers)) 10)

; A text stands for what the constants of the library make of its bytes, so it rests on what they
; rest on. In this file, which is written by hand, the bytes come from an axiom. Lean's command
; does not look into a text.
!(test (reads "text") (Stated 13))
!(test (rests "String") ())
!(test (rests "text") ("UInt8.ofNat"))

; Two theorems citing each other cannot supply the first proof.
!(test (reads-another "each-other") (Invalid 1 10 (Undeclared 3)))
!(test (axioms:of "P") (Rests "P" ("P")))
!(test (axioms:of "first") (NotDeclared "first"))
!(test (axioms:of "second") (NotDeclared "second"))
; Without its last line the file does not declare what the first of them cites.
!(test (let* (($lines (fs:read-lines "../statements/files/each-other.ndjson"))
              ((cons $_last $more) (reverse $lines)) ($before (reverse $more)))
         (statement:read $before (Axioms Nobody)))
  (Invalid 1 10 (Undeclared 3)))
!(test (axioms:of "first") (NotDeclared "first"))
!(test (axioms:of "second") (NotDeclared "second"))
