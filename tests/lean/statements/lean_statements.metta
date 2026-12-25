; What the reader of Lean's files states, and which files it refuses. Run it in its own directory.
;
; files/records.ndjson, files/nested.ndjson and files/levels.ndjson are what Lean 4.38 exports of
; Records.lean, Nested.lean and Levels.lean, and files/older.ndjson is what Lean 4.37 exports of
; propext, Classical.choice and Or.symm, in the format 3.1; the other files are written by hand.
; What is said here about a file, that it is right or wrong, is what Lean 4.38 says of it.
!(import! &self system)
!(import! &self "../../../lib/lean_statements.metta")
!(import! &self "changes.metta")
(= (lines $name) (let $path (str:concat (str:concat "files/" $name) ".ndjson") (fs:read-lines $path)))
(= (reads $name $to) (let $lines (lines $name) (said $lines $to)))
; The verdict, without the reason that a refusal gives.
(= (said $lines $to)
   (case (statement:read $lines $to)
     (((Refused $_stated $line $_why) (Refused $line)) ($verdict $verdict))))

; ---- The sentences. The file identity declares
;     def identity.{u} : {A : Sort u} -> A -> A := fun {A} x => x
;     axiom P : Prop
;     theorem P.7 : P -> P := @identity.{0} P
!(bind! &told (new-state ()))
(= (statement:tell Listener $sentence)
   (let $told (get-state &told) (change-state! &told (cons $sentence $told))))
(= (told $name)
   (let* (($_none (change-state! &told ())) ($_verdict (reads $name Listener)))
     (reverse (get-state &told))))
!(test (told "identity")
  ((begin)
   (terms in 0 ((app "@tuple" "lean:anonymous")))
   (terms il 0 ((app "@tuple" "lean:zero")))
   (terms in 1 ((app "@tuple" "lean:str" 0 "u") (app "@tuple" "lean:str" 0 "A") (app "@tuple" "lean:str" 0 "x")
                (app "@tuple" "lean:str" 0 "identity")))
   (terms il 1 ((name 1)))
   (terms ie 0 ((app "@tuple" "lean:sort" (of il 1)) (bound 0) (bound 1)
                (app "@tuple" "lean:pi" (of ie 1) (lam (of ie 2)))
                (app "@tuple" "lean:pi" (of ie 0) (lam (of ie 3)))
                (app "@tuple" "lean:lam" (of ie 1) (lam (of ie 1)))
                (app "@tuple" "lean:lam" (of ie 0) (lam (of ie 5)))))
   (terms made 0 ((app "@tuple" "Says" (of ie 4) (app "@tuple" "Defined" (of ie 6)))
                  (app "@tuple" "ForLevels" (abstract (name 1) 0))))
   (publish (of in 4) (of made 1))
   (terms made 2 ((app "@tuple" "Zero") (app "@tuple" "Odd" 2)))
   (hint (height (of in 4) (of made 3)))
   (terms in 5 ((app "@tuple" "lean:str" 0 "P")))
   (terms ie 7 ((app "@tuple" "lean:sort" (of il 0))))
   (terms made 4 ((app "@tuple" "Says" (of ie 7) (app "@tuple" "Assumed"))))
   (publish (of in 5) (of made 4))
   (assumes (of in 5))
   (terms in 6 ((app "@tuple" "lean:num" 5 (integer 7))))
   (terms il 2 ((app "@tuple" "lean:succ" (of il 0))))
   (terms ie 8 ((app "@tuple" "Const" (app "@tuple" "Declared" (of in 5)))
                (app "@tuple" "lean:pi" (of ie 8) (lam (of ie 8)))
                (app "@tuple" "Const" (app "@tuple" "AtLevel" (app "@tuple" "Declared" (of in 4)) (of il 0)))
                (app "@tuple" "lean:app" (of ie 10) (of ie 8))))
   (terms made 5 ((app "@tuple" "Says" (of ie 9) (app "@tuple" "Proved" (of ie 11)))))
   (publish (of in 6) (of made 5))))

; ---- Whole files. The type of Nested.Q is a definition, so the one who is told has to say what it
; is when it is computed: here, that it has one index and ends in the universe 1.
(= (statement:tell Knows $_sentence) ())
(= (statement:computed Knows (Telescope $type) () ()) (Arity $type 1 (of il 1)))
!(test (reads "identity" Nobody) (Stated 3))
!(test (reads "small" Nobody) (Stated 3))
!(test (reads "records" Nobody) (Stated 17))
!(test (reads "nested" Knows) (Stated 11))
!(test (reads "nested" Nobody) (Refused 861))
!(test (reads "levels" Nobody) (Stated 9))

; ---- The format 3.1 says of a type that it is recursive, or reflexive, and none of the other flags. The
; reader states the same about such a file: here all types of a file are written like this. Only the
; types in Prop with recursors into Prop are taken for those with fields of every universe, which have
; no projections: so these flags are changed first. The entries of made have other numbers, because
; there are questions more; so they are written out in what is stated.
(= (older-lines $lines)
   (case $lines
     ((() ())
      ((cons $line $more)
       (let* (($first (older-line $line)) ($rest (older-lines $more))) (cons $first $rest))))))
(= (older-line $line)
   (case (json:parse $line)
     (((JsonObject ((JsonPair "inductive" (JsonObject $parts))))
       (let* (($older (older-parts $parts)) ($record (JsonObject ((JsonPair "inductive" (JsonObject $older))))))
         (json:stringify $record)))
      ($_ $line))))
(= (older-parts $parts)
   (case $parts
     ((() ())
      ((cons (JsonPair "types" (JsonArray $types)) $more)
       (let $older (older-types $types) (cons (JsonPair "types" (JsonArray $older)) $more)))
      ((cons $part $more) (let $rest (older-parts $more) (cons $part $rest))))))
(= (older-types $types)
   (case $types
     ((() ())
      ((cons (JsonObject $flags) $more)
       (let* (($kept (older-flags $flags)) ($rest (older-types $more)))
         (cons (JsonObject (cons (JsonPair "isReflexive" false) $kept)) $rest))))))
(= (older-flags $flags)
   (case $flags
     ((() ())
      ((cons (JsonPair $key $x) $more)
       (let $rest (older-flags $more)
         (if (is-member $key ("hasEta" "hasLargeElim" "hasProjections" "isImpredicative" "isK")) $rest
             (cons (JsonPair $key $x) $rest)))))))
(= (statement:computed Knows (Admitted $_scheme) $_levels $_variables) (NotAdmitted))
(= (statement:computed Listener $question $levels $variables)
   (statement:computed Knows $question $levels $variables))
(= (told-of $lines)
   (let* (($_none (change-state! &told ())) ($_empty (remove-atom &entries (Entry $_n $_form)))
          ($verdict (said $lines Listener)) ($sentences (reverse (get-state &told)))
          ($written (written-out $sentences)))
     ($verdict $written)))
!(bind! &entries (new-space))
(= (written-out $sentences)
   (case $sentences
     ((() ())
      ((cons (terms made $first $forms) $more)
       (let $_kept (keep-entries $first $forms) (written-out $more)))
      ((cons $sentence $more)
       (let* (($one (with-forms $sentence)) ($rest (written-out $more))) (cons $one $rest))))))
(= (keep-entries $n $forms)
   (case $forms
     ((() true)
      ((cons $form $more)
       (let* (($_kept (add-atom &entries (Entry $n $form))) ($next (+ $n 1))) (keep-entries $next $more))))))
(= (with-forms $x)
   (case $x
     (((of made $n) (form-of $n))
      ((cons $first $more)
       (let* (($one (with-forms $first)) ($rest (with-forms $more))) (cons $one $rest)))
      ($_ $x))))
(= (form-of $n) (let $form (match &entries (Entry $n $f) $f) (form-out $form)))
; In a form of this table a number is the entry with this number, except as part of one of these.
(= (form-out $x)
   (case $x
     (((of made $n) (form-of $n)) ((of $_table $_n) $x)
      ((name $_n) $x) ((bound $_n) $x) ((integer $_n) $x)
      ((cons $first $more)
       (let* (($one (form-out $first)) ($rest (form-out $more))) (cons $one $rest)))
      ($_ (case (get-type $x) ((Number (form-of $x)) ($_type $x)))))))
(= (as-in-the-older $name $changes)
   (let* (($file (lines $name)) ($lines (changed $file $changes))
          ($older (older-lines $lines)) (($verdict $new) (told-of $lines))
          (($same $old) (told-of $older)))
     ($verdict (== $verdict $same) (== $new $old) (== $lines $older))))
(= (into-prop $line $k $projections)
   (superpose ((cons $line ("inductive" "types" $k "isImpredicative" true))
               (cons $line ("inductive" "types" $k "hasProjections" $projections)))))
!(test (let $changes (collapse (superpose ((into-prop 58 0 false) (into-prop 58 1 false)
                                           (into-prop 445 0 false) (into-prop 445 1 false))))
         (as-in-the-older "records" $changes)) ((Stated 17) true true false))
!(test (as-in-the-older "records" ()) ((Stated 17) true false false))
!(test (as-in-the-older "nested" ()) ((Stated 11) true true false))
; What it says is compared all the same.
!(test (let* (($lines (lines "records")) ($older (older-lines $lines))
              ($new (changed $older ((58 "inductive" "types" 0 "isRec" false))))) (said $new Knows)) (Refused 58))
; In this format a recursor into Prop says how it computes, as every other one does: line 204 has the two
; rules of Or.rec. One of them alone, or both in another order, are not what belongs to Or. In the newer
; format such a recursor has no rules, as the first one in line 58 of the records.
(= (with-rules $name $n $change)
   (let* (($lines (lines $name)) ($new (changed $lines (($n "inductive" "recs" 0 "rules" $change)))))
     (said $new Nobody)))
!(test (reads "older" Nobody) (Stated 7))
!(test (collapse (with-rules "older" 204 (superpose ((Without 0) (Without 1) (Twice 1) (Exchanged 1)))))
       ((Refused 204) (Refused 204) (Refused 204) (Refused 204)))
!(test (let $rule (JsonObject ((JsonPair "ctor" 4) (JsonPair "nfields" 1) (JsonPair "rhs" 1)))
         (with-rules "records" 58 (And $rule)))
       (Refused 58))
; Neither does this format say that a recursor does less than it could, so the reader asks whether one that
; does more would be admitted. If it is, then the file is wrong: the recursor of Iff, in line 66, does not
; compute with K. Without an answer nothing is known, and the reading ends there too. The newer format says
; it, and there nothing is asked.
(= (statement:tell Admits $_sentence) ())
(= (statement:computed Admits (Admitted $_scheme) $_levels $_variables) (Admitted))
(= (statement:tell Silent $_sentence) ())
(= (statement:computed Silent $_question $_levels $_variables) (empty))
!(test (reads "older" Admits) (Refused 66))
!(test (reads "older" Silent) (Refused 66))
!(test (reads "records" Admits) (Stated 17))
!(test (reads "records" Silent) (Stated 17))

; ---- One line of the file identity is written in another way. Each line of files/lines.tsv has the
; number of the line, who refuses the file then, what is different, and the new line. It is the
; reader, at this line; or the kernel, because of what the reader states; or nobody.
(= (unlike-the-lines $table $lines)
   (let* (((cons $row (cons $by (cons $what (cons $text ())))) (superpose $table))
          ($n (str:string->number $row)) ($who (str:string->symbol $by))
          ($new (with-text $lines $n $text)) ($verdict (said $new Nobody)))
     (if (as-said $who $n 3 $verdict) right ($n $what $verdict))))
(= (as-said $who $n $stated $verdict)
   (case $verdict
     (((Refused $n) (== $who reader))
      ((Stated $stated) (or (== $who kernel) (== $who nobody)))
      ($_ false))))
!(test (let* (($texts (fs:read-lines "files/lines.tsv")) ($table (rows $texts)) ($lines (lines "identity")))
         (tally (collapse (unlike-the-lines $table $lines))))
       (38 ()))
; The first line is a header, whatever it says; but it says it in an object.
(= (with-header $text)
   (let* (($lines (lines "identity")) ($new (with-text $lines 1 $text))) (said $new Nobody)))
!(test (with-header "{\"meta\":{}}") (Stated 3))
!(test (with-header "{\"meta\":{\"format\":{\"version\":3},\"more\":[]}}") (Stated 3))
!(test (with-header "{\"meta\":null}") (Refused 1))
!(test (with-header "{\"meta\":{},\"in\":1}") (Refused 1))
; A line is not there, or it stands there twice; or an empty one follows.
(= (with-other-lines $how $n)
   (let* (($lines (lines "identity")) ($new ($how $lines $n))) (said $new Nobody)))
!(test (with-other-lines without 0) (Refused 1))
!(test (with-other-lines without 15) (Refused 16))
!(test (with-other-lines twice 0) (Refused 2))
!(test (with-other-lines twice 13) (Refused 15))
!(test (with-other-lines twice 15) (Refused 17))
!(test (with-other-lines append ("")) (Refused 25))

; ---- One value of a file is another one. Each change in the table values-of-records begins with who
; refuses the file then, as above.
(= (with $name $changes)
   (let* (($lines (lines $name)) ($new (changed $lines $changes))) (said $new Knows)))
(= (unlike-the-values $lines)
   (let* (($table (values-of-records)) ((cons $n (cons $kind $rows)) (superpose $table))
          ((cons $who $change) (superpose $rows)) ($changes (at-line $n $kind $change))
          ($new (changed $lines $changes)) ($verdict (said $new Nobody)))
     (if (as-said $who $n 17 $verdict) right ($n $kind $who $change $verdict))))
!(test (let $lines (lines "records") (tally (collapse (unlike-the-values $lines)))) (202 ()))

; ---- What a declaration names is another term, constant or name. (FILE LINE CHANGE...): with these
; changes, each at a line of its own, the reader refuses the declaration at LINE.
(= (other-names) (
   ; The type of a constructor: it has a parameter less than the type; a variable is without its
   ; binder; the type is at other parameters, or at other levels, than those of the declaration;
   ; a constructor of the same declaration stands there; it has a field less than the record says.
   (nested 60 (9 "forallE" "body" 0)) (nested 60 (16 "bvar" 2)) (nested 85 (16 "bvar" 0))
   (records 413 (380 "const" "us" (3 2))) (nested 60 (17 "const" "name" 5)) (nested 60 (23 "forallE" "body" 3))
   ; W is nested in P at a type that depends on the first argument of W.mk.
   (nested 925 (866 "app" "arg" 14))
   ; Two nested types whose levels are not written in the same way, and the record counts them as one;
   ; and the same type twice, which the record counts as two.
   (levels 241 (109 "const" "us" (8))) (levels 241 (241 "inductive" "types" 0 "numNested" 3))
   ; The type of a type: it goes into no universe; it has an index, and the record says none; it
   ; mentions the new types, as the type itself or as the type of an index.
   (records 225 (188 "forallE" "body" 59)) (records 413 (377 "forallE" "body" 57))
   (records 58 (58 "inductive" "types" 1 "type" 1)) (records 445 (445 "inductive" "types" 1 "type" 316))
   ; The name of a recursor: T.rec, or D.rec_1, D.rec_2, … for as many types as there are nested ones.
   (nested 406 (225 "str" "str" "rec_x")) (nested 406 (225 "str" "str" "rec_0")) (nested 406 (225 "str" "str" "rec_01"))
   (nested 406 (225 "str" "str" "rec_4")) (nested 406 (225 "str" "pre" 16))
   (nested 406 (406 "inductive" "recs" 1 "name" 40) (406 "inductive" "recs" 2 "name" 39))
   (nested 800 (800 "inductive" "recs" 0 "name" 58) (800 "inductive" "recs" 1 "name" 56))
   ; Lean calls the nested types _nested.… while it checks them, so no constructor mentions such a
   ; name, not even as its own type.
   (nested 60 (2 "str" "str" "_nested"))
   ; A recursor stays as it is although all the rest is marked unsafe; one level parameter twice;
   ; one type with a level parameter, and the other one without.
   (records 58 (58 "inductive" "types" 0 "isUnsafe" true) (58 "inductive" "types" 1 "isUnsafe" true)
               (58 "inductive" "ctors" 0 "isUnsafe" true) (58 "inductive" "ctors" 1 "isUnsafe" true))
   (records 58 (58 "inductive" "recs" 0 "levelParams" (1 1)))
   (records 58 (58 "inductive" "types" 1 "levelParams" (1)))))
(= (unlike-the-names)
   (let* (($table (other-names)) ((cons $name (cons $line $changes)) (superpose $table))
          ($file (repr $name)) ($verdict (with $file $changes)))
     (if (== $verdict (Refused $line)) right ($name $line $changes $verdict))))
!(test (tally (collapse (unlike-the-names))) (24 ()))
; The recursors for nested types have numbers in the order in which Lean finds these types; where they
; stand in the record says nothing. If only their rules tell two of them apart, then the kernel sees
; that they are exchanged, and not the reader.
!(test (with "nested" ((406 "inductive" "recs" (Exchanged 2)))) (Stated 11))
!(test (with "nested" ((564 "inductive" "recs" 0 "name" 46) (564 "inductive" "recs" 2 "name" 44)))
       (Stated 11))
; The recursor of N is not in the file. Lean makes it all the same, so its name is taken.
!(test (with "small" ((24 "inductive" "recs" (Without 0)))) (Stated 3))
!(test (let* (($lines (lines "small")) ($older (older-lines $lines))
              ($new (changed $older ((24 "inductive" "recs" (Without 0)))))) (said $new Knows)) (Stated 3))
!(test (with "small" ((24 "inductive" "recs" (Without 0)) (28 "str" "pre" 2) (28 "str" "str" "rec")))
       (Refused 29))

; ---- What the sentences mean. One who keeps the entries can say what a number or a text is, and which
; constants are cited.
!(bind! &kept (new-space))
(= (statement:tell Keeps $sentence)
   (case $sentence
     (((begin)
       (let* (($_no_entry (remove-atom &kept (Entry $_table $_n $_entry)))
              ($_no_publication (remove-atom &kept (Published $_c $_s))))
         (remove-atom &kept (Named $_what $_name))))
      ((terms $table $first $entries) (keep $table $first $entries))
      ((publish $c $s) (add-atom &kept (Published $c $s)))
      ((assumes $c) (add-atom &kept (Named assumes $c)))
      ((aside $c) (add-atom &kept (Named aside $c)))
      ($_ ()))))
(= (keep $table $n $entries)
   (case $entries
     ((() ())
      ((cons $entry $more)
       (let* (($_kept (add-atom &kept (Entry $table $n $entry))) ($next (+ $n 1)))
         (keep $table $next $more))))))
(= (entry (of $table $n)) (match &kept (Entry $table $n $entry) $entry))

; The file literals declares what numbers, texts and arrays of bytes are made of. Its line 213 is the
; term 168, a literal.
(= (literal $line)
   (let* (($lines (lines "literals")) ($new (with-text $lines 213 $line)) ((Stated 13) (said $new Keeps))
          ((app "@tuple" "lean:lit" $literal) (entry (of ie 168))))
     (case $literal
       (((app "@tuple" "Number" $_numbers $digits) (number-of $digits))
        ((app "@tuple" "Written" $_texts $bytes) (bytes-of $bytes))))))
(= (number-of (of $table $n))
   (case (entry (of $table $n))
     (((app "@tuple" "Zero") 0)
      ((app "@tuple" "Odd" $more) (let $half (number-of (of $table $more)) (+ (* 2 $half) 1)))
      ((app "@tuple" "Even" $more) (let $half (number-of (of $table $more)) (* 2 $half))))))
(= (bytes-of $bytes)
   (case (entry $bytes)
     (((app "@tuple" "Empty") ())
      ((app "@tuple" "Then" $byte $more)
       (let* (($b (number-of $byte)) ($others (bytes-of (of made $more)))) (cons $b $others))))))
!(test (literal "{\"ie\":168,\"natVal\":\"0\"}") 0)
!(test (literal "{\"ie\":168,\"natVal\":\"1\"}") 1)
!(test (literal "{\"ie\":168,\"natVal\":\"1000000000001\"}") 1000000000001)
!(test (literal "{\"ie\":168,\"natVal\":\"36893488147419103233\"}") 36893488147419103233)
!(test (literal "{\"ie\":168,\"byteArrayVal\":\"\"}") ())
!(test (literal "{\"ie\":168,\"byteArrayVal\":\"00ff10\"}") (0 255 16))
!(test (literal "{\"ie\":168,\"strVal\":\"\"}") ())
!(test (literal "{\"ie\":168,\"strVal\":\"aé€😀\"}") (97 195 169 226 130 172 240 159 152 128))
!(test (literal "{\"ie\":168,\"strVal\":\"\\n\\\"\\u00e9\\ud83d\\ude00\"}") (10 34 195 169 240 159 152 128))

; A constant is told as what it is, a type, a constructor or another one, also where it is cited
; before the declaration that makes it one. In the changed file all declarations stand at the end,
; the last one first.
(= (declarations-last $lines $kept $last)
   (case $lines
     ((() (let $front (reverse $kept) (append $front $last)))
      ((cons $line $more)
       (if (or (str:starts-with $line "{\"inductive\"") (str:starts-with $line "{\"def\""))
           (declarations-last $more $kept (cons $line $last))
           (declarations-last $more (cons $line $kept) $last))))))
(= (constants $lines)
   (let (Stated 3) (said $lines Keeps)
     (collapse (match &kept (Entry ie $n (app "@tuple" "Const" $constant)) ($n $constant)))))
!(test (let* (($lines (lines "small")) ($new (declarations-last $lines () ()))) (constants $new))
       ((1 (app "@tuple" "Member" (app "@tuple" "Declared" (of in 2)) (of place 0)))
        (2 (app "@tuple" "ConstructorOf" (app "@tuple" "Member" (app "@tuple" "Declared" (of in 2)) (of place 0)) (of place 0)))
        (17 (app "@tuple" "Member" (app "@tuple" "Declared" (of in 2)) (of place 0)))
        (18 (app "@tuple" "Declared" (of in 5)))
        (19 (app "@tuple" "ConstructorOf" (app "@tuple" "Member" (app "@tuple" "Declared" (of in 2)) (of place 0)) (of place 0)))))

; What is published, with the constants that it cites.
(= (citations $lines)
   (let $_verdict (said $lines Keeps)
     (collapse (match &kept (Published $c $s) (let $cited (cited $s) ($c cites $cited))))))
(= (cited $entry)
   (let $all (collapse (cites $entry)) (unique-atom $all)))
(= (cites $term)
   (case $term
     (((of made $n) (let $entry (entry (of made $n)) (cites $entry)))
      ((of ie $n) (let $entry (entry (of ie $n)) (cites $entry)))
      ((app "@tuple" "Declared" $c) $c)
      ((cons $x $more) (superpose ((cites $x) (cites $more))))
      ($_ (empty)))))
; What is marked unsafe or partial is not published, so what cites it has nothing to stand on. It is
; said that it is left aside, as it is said of each axiom that it is one.
!(test (let $lines (lines "small") (citations $lines))
       (((of in 2) cites ()) ((of in 5) cites ((of in 2))) ((of in 6) cites ((of in 5) (of in 2)))))
!(test (let* (($lines (lines "small")) ($new (changed $lines ((29 "def" "safety" "partial"))))) (citations $new))
       (((of in 2) cites ()) ((of in 6) cites ((of in 5) (of in 2)))))
(= (rests-on $lines)
   (let $_verdict (said $lines Keeps) (collapse (match &kept (Named $what $c) ($what $c)))))
!(test (let* (($lines (lines "small")) ($new (changed $lines ((29 "def" "safety" "partial"))))) (rests-on $new))
       ((aside (of in 5))))
!(test (let* (($lines (lines "small"))
              ($new (changed $lines ((24 "inductive" everywhere "isUnsafe" false true) (29 "def" "safety" "unsafe")
                                     (33 "def" "safety" "unsafe")))))
         (rests-on $new))
       ((aside (of in 2)) (aside (of in 3)) (aside (of in 4)) (aside (of in 5)) (aside (of in 6))))
; The recursor of P is marked unsafe, and Quot.sound is an axiom.
!(test (let* (($lines (lines "records")) ($new (changed $lines ((58 "inductive" "recs" 0 "isUnsafe" true))))) (rests-on $new))
       ((aside (of in 11)) (assumes (of in 66))))

; A name may stand before its declaration, and so two theorems can cite each other. The reader states
; them as they are. Whoever is told (publish C S) must have S admitted before it issues C: then the
; first of the two has nothing to stand on. If a whole file were issued first and asked for
; afterwards, then each of them would prove the other. The second file has the same two theorems,
; and there the first one has a proof of its own.
!(test (let $lines (lines "each-other") (citations $lines))
       (((of in 1) cites ()) ((of in 2) cites ((of in 1) (of in 3))) ((of in 3) cites ((of in 1) (of in 2)))))
!(test (let $lines (lines "one-after-the-other") (citations $lines))
       (((of in 1) cites ()) ((of in 2) cites ((of in 1))) ((of in 3) cites ((of in 1) (of in 2)))))

; ---- How a name is written. The file names declares an axiom with each of these names: the one
; without parts, the text 7 and the number 7, the texts a and b and the text a.b, the empty text,
; the texts a, 1 and 2 beside a and 1».«2, and the texts «a and b» beside the text a.«b». No two of
; them are written alike.
!(test (reads "names" Nobody) (Stated 10))
!(test (let $spelled (collapse (match &statement:constants (Stands $c $_what) (statement:spelled $c)))
         (msort $spelled))
  ("" "7" "a.b" "a.«1».«2»" "a.«1»».«2»" "«7»" "«a.b»" "«a.«b»»»" "««a».«b»»»" "«»"))

; ---- A file on the disk is read line by line. One that cannot be read to its end is neither right
; nor wrong.
(= (as-file $text $to)
   (let* (($path (for-a-moment)) ($_written (fs:write $path $text))
          ($verdict (statement:file $path $to)) ($_removed (gone $path)))
     (case $verdict (((Unread $path $why) (Unread $why)) ($_ $verdict)))))
(= (for-a-moment) (str:concat (system:runtime-root) "/runtime/lean/statements.ndjson"))
(= (gone $path) (if (fs:exists $path) (fs:remove $path) true))
(= (whole $lines) (let $text (str:join "\n" $lines) (str:concat $text "\n")))
(= (without-the-last $n $text)
   (let* (($all (str:byte-length $text)) ($end (- $all $n))) (str:byte-slice $text 0 $end)))
!(test (let $text (fs:read-text "files/identity.ndjson") (as-file $text Nobody)) (Stated 3))
; Its last line is whole without the end of the line, and not without its last bracket.
!(test (let* (($text (fs:read-text "files/identity.ndjson")) ($cut (without-the-last 1 $text)))
         (as-file $cut Nobody))
       (Stated 3))
!(test (let* (($text (fs:read-text "files/identity.ndjson")) ($cut (without-the-last 2 $text)))
         (as-file $cut Nobody))
       (Unread (Unfinished 24)))
!(test (let* (($text (fs:read-text "files/identity.ndjson")) ($cut (without-the-last 40 $text)))
         (as-file $cut Nobody))
       (Unread (Unfinished 24)))
; No line may be longer than so many bytes. The first line has the most, 133 with its end.
(= (if-the-longest-is $n)
   (let* (($before (get-state &statement:longest)) ($_n (change-state! &statement:longest $n))
          ($text (fs:read-text "files/identity.ndjson")) ($verdict (as-file $text Nobody))
          ($_before (change-state! &statement:longest $before)))
     $verdict))
!(test (if-the-longest-is 133) (Stated 3))
!(test (if-the-longest-is 132) (Unread (TooLong 1)))
; A line that is refused ends the reading. A stream does not go back: with a second answer for a
; line before it the reading would go on behind the line that is refused.
(= (stands-in $line $part) (< -1 (str:find-index $part $line)))
(= (refuses-axioms $line) (if (stands-in $line "\"axiom\"") (empty) true))
(= (says-it-twice $line)
   (if (stands-in $line "\"meta\"") (superpose (true true)) (refuses-axioms $line)))
(= (accepts-all $_line) true)
(= (read-with $do) (collapse (statement:each (File "files/identity.ndjson") $do)))
(= (given-to $do) (let $lines (lines "identity") (collapse (statement:each (Lines $lines) $do))))
!(test (read-with accepts-all) (done))
!(test (given-to accepts-all) (done))
!(test (read-with refuses-axioms) ())
!(test (given-to refuses-axioms) ())
!(test (read-with says-it-twice) ())
!(test (given-to says-it-twice) ())
; There is no such file; or it has to be read a second time, and is gone by then.
(= (unread $verdict) (case $verdict (((Unread $_why) unread) ($_ $verdict))))
(= (statement:tell Removes $sentence)
   (case $sentence (((begin) (let $path (for-a-moment) (gone $path))) ($_ true))))
!(test (case (statement:file "files/none.ndjson" Nobody)
         (((Unread "files/none.ndjson" $_why) unread) ($verdict $verdict)))
       unread)
!(test (let* (($lines (lines "small")) ($new (declarations-last $lines () ())) ($text (whole $new)))
         (as-file $text Nobody))
       (Stated 3))
!(test (let* (($lines (lines "small")) ($new (declarations-last $lines () ())) ($text (whole $new))
              ($verdict (as-file $text Removes)))
         (unread $verdict))
       unread)

; ---- A long file: a term with N applications, each of them inside of the next one, and N definitions,
; each of which cites the one before it. The reader needs a time that grows as the file does: if it
; grew with the square, then this test would not end while somebody waits for it.
(= (long $n)
   (let* (((cons $header (cons $name $_more)) (lines "each-other")) ($front ("{\"ie\":0,\"sort\":0}" $name $header))
          ($terms (applications 1 $n $front)) ($all (definitions 1 $n $terms)))
     (reverse $all)))
(= (applications $k $n $before)
   (if (< $n $k) $before
       (let* (($m (- $k 1)) ($next (+ $k 1))
              ($app (JsonObject ((JsonPair "fn" $m) (JsonPair "arg" 0))))
              ($term (json:stringify (JsonObject ((JsonPair "ie" $k) (JsonPair "app" $app))))))
         (applications $next $n (cons $term $before)))))
(= (definitions $k $n $before)
   (if (< $n $k) $before
       (let* (($c (+ $k 1)) ($e (+ $n $k)) ($value (- $e 1))
              ($num (JsonObject ((JsonPair "pre" 1) (JsonPair "i" $k))))
              ($name (json:stringify (JsonObject ((JsonPair "in" $c) (JsonPair "num" $num)))))
              ($def (JsonObject ((JsonPair "all" (JsonArray ($c))) (JsonPair "hints" "abbrev")
                                 (JsonPair "levelParams" (JsonArray ())) (JsonPair "name" $c)
                                 (JsonPair "safety" "safe") (JsonPair "type" 0) (JsonPair "value" $value))))
              ($definition (json:stringify (JsonObject ((JsonPair "def" $def)))))
              ($const (JsonObject ((JsonPair "name" $c) (JsonPair "us" (JsonArray ())))))
              ($constant (json:stringify (JsonObject ((JsonPair "ie" $e) (JsonPair "const" $const))))))
         (definitions $c $n (cons $constant (cons $definition (cons $name $before)))))))
!(test (let $lines (long 8192) (said $lines Nobody)) (Stated 8192))
