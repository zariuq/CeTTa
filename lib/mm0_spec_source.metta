; Reads specification files of Metamath Zero (.mm0), statement by statement.
;
;   (mm0-spec:each-statement SOURCE DO)
;                                       calls (DO PLACE STATEMENT) for the statements of the source, which is
;                                       (File FILE) or (Lines LINES), one after the other as long as DO answers
;                                       true. The answer is done, or else what DO has answered instead of true,
;                                       (Stopped (PLACE) WHY) if the text is no statement, or (NoFile FILE WHY)
;   (mm0-spec:name NAME)                the text of a name in a statement
;   (mm0-spec:inside TEXT)              a formula or a file name without the signs around it
;
; The grammar langdef/mm0/Mm0Syntax.module says what a statement is. A PLACE is (specification LINE) with the line
; where the statement begins, or (specification FILE LINE) in a file that is imported. An import stands for the
; statements of its file, which is looked for from the folder of the file that has the import. They are read once, at
; the first import of the file: what holds in them (notations, for instance) holds behind it. mm0.md has no import:
; MM0's own tools join such files before they check them.
;
; The text is parsed in pieces that end where a statement and a line end. A piece is parsed as it stands, and
; begins behind a piece that was parsed to its end. So if a cut were in a wrong place, then no other text would be
; read instead: a piece would not parse.
!(import! &self "checker_session.metta")
!(import! &self str)
!(import! &self fs)
!(import! &self re)

; Where the reader is: (FILE PATH LINE FIRST OPEN LINES). FILE is the name of an imported file or none, PATH where
; the file is, or none for lines, and LINE the number of the last line. The piece that is not complete are the
; LINES, the last one first, from the line FIRST on, and OPEN is "$" if a formula is open at their end, or "".
!(bind! &mm0-spec:at (new-state none))
; (Import PATH open) as long as this file is read, then (Import PATH read).
!(bind! &mm0-spec:imports (new-space))
; Keep the exact bytes parsed as the main specification. In particular
; an input declaration distinguishes a final newline from end of file.
!(bind! &mm0-spec:source (new-state ""))
; What is not looked into for the end of a statement: comments, formulas and file names.
!(bind! &mm0-spec:quoted (new-state (re:compile "--.*|\\$[^$]*\\$|\"[^\"]*\"")))

!(bind! &mm0-spec:parser (new-state none))
(= (mm0-spec:parser)
   (let $parser (get-state &mm0-spec:parser)
     (if (== $parser none)
         (let* (($made (checker:source-parser "mm0/Mm0Syntax.module" "Spec" "Mm0File"))
                ($_kept (change-state! &mm0-spec:parser $made))) $made) $parser)))

(= (mm0-spec:each-statement $source $do)
   (let $_none (checker:empty &mm0-spec:imports (Import $_path $_state))
     (case $source
       (((File $file)
         (case (fs:try-canonical-path $file)
           (((FS:CanonicalPath $path) (mm0-spec:read-file none $path $do))
            ((FS:CanonicalPathFault $why) (NoFile $file $why)))))
        ((Lines $lines)
         (let $_text (change-state! &mm0-spec:source (str:join "\n" $lines))
           (mm0-spec:read-lines $source none none $do)))))))
(= (mm0-spec:read-file $file $path $do)
   (let* (($_open (add-atom &mm0-spec:imports (Import $path open)))
          ($end (if (== $file none)
                    (case (fs:read-text-result $path 0 "raw")
                      ((("ok" $text)
                        (let $_text (change-state! &mm0-spec:source $text)
                          (mm0-spec:read-lines (Lines (str:split "\n" $text)) none $path $do)))
                       ($fault (NoFile $path $fault))))
                    (mm0-spec:read-lines (File $path) $file $path $do)))
          ($_closed (checker:empty &mm0-spec:imports (Import $path open)))
          ($_read (add-atom &mm0-spec:imports (Import $path read))))
     $end))
(= (mm0-spec:read-lines $source $file $path $do)
   (let* (($_begin (change-state! &mm0-spec:at ($file $path 0 1 "" ())))
          ($end (checker:each-line $source (mm0-spec:line $do))))
     (if (== $end done) (let $last (mm0-spec:piece $do) (if (== $last true) done $last)) $end)))

(= (mm0-spec:line $do $line)
   (let* ((($file $path $n $first $open $lines) (get-state &mm0-spec:at)) ($now (+ $n 1))
          ($begin (if (== $lines ()) $now $first)) ($seen (str:join "" (str:split " " $line))))
     ; What nobody sees, or what is no text in UTF-8, is not read.
     (if (== (checker:has-unprintable $seen) false)
         (let* (($rest (re:replace-literal (get-state &mm0-spec:quoted) (str:concat $open $line) ""))
                ($still (if (< (str:find-index "$" $rest) 0) "" "$")) ($words (str:trim $line))
                ($empty (and (== $lines ()) (or (== $words "") (str:starts-with $words "--"))))
                ($_at (change-state! &mm0-spec:at
                         ($file $path $now $begin $still (if $empty () (cons $line $lines))))))
           (if (and (== $still "") (str:ends-with (str:trim $rest) ";")) (mm0-spec:piece $do) true))
         (Stopped ((mm0-spec:place $file $now)) (NotRead InvisibleCharacter)))))
(= (mm0-spec:place $file $line) (if (== $file none) (specification $line) (specification $file $line)))

(= (mm0-spec:piece $do)
   (let* ((($file $path $n $first $_open $lines) (get-state &mm0-spec:at)) ($place (mm0-spec:place $file $first))
          ($_empty (change-state! &mm0-spec:at ($file $path $n 1 "" ())))
          ($text (str:join "\n" (reverse $lines))))
     (case (checker:read (mm0-spec:parser) $text $first)
       (((Tree (Mm0Statements $statements)) (mm0-spec:statements $do $place $statements))
        ($why (Stopped ($place) $why))))))
(= (mm0-spec:statements $do $place $statements)
   (case $statements
     ((() true)
      ((cons $statement $more)
       (let $said (case $statement
                    (((Mm0Import $text) (mm0-spec:import $do $place (mm0-spec:inside $text)))
                     ($_ ($do $place $statement))))
         (if (== $said true) (mm0-spec:statements $do $place $more) $said))))))

(= (mm0-spec:import $do $place $file)
   (let* (($at (get-state &mm0-spec:at)) (($_file $here $_n $_first $_open $_lines) $at)
          ($found (if (== $here none) (fs:try-canonical-path $file) (fs:try-canonical-from-file $here $file))))
     (case $found
       (((FS:CanonicalPath $path)
         (case (collapse (match &mm0-spec:imports (Import $path $state) $state))
           ((() (let* (($end (mm0-spec:read-file $file $path $do)) ($_back (change-state! &mm0-spec:at $at)))
                  (if (== $end done) true $end)))
            ((read) true)
            ($_ (Stopped ($place) (NotRead (ImportsItself $file)))))))
        ((FS:CanonicalPathFault $why) (NoFile $file $why))))))

(= (mm0-spec:inside $text) (str:byte-slice $text 1 (- (str:byte-length $text) 1)))
; The label of a word that has a meaning elsewhere ends with the word, for instance Mm0Name_max.
(= (mm0-spec:name $name)
   (case $name
     (((Mm0IsName $x) $x) ((Mm0IsUnderName $x) $x)
      (($label) (let ($_name $word) (str:split "_" (str:symbol->string $label)) $word)))))
