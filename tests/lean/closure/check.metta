; make test-lean-closure
; Compare exact selected rows, then replay the resulting files with the
; compiled definition. The extractor reads syntax and gives no verdict.
!(import! &self proc)
!(import! &self fs)
!(import! &self system)
!(import! &self "../statements/changes.metta")

(= (arguments) (map-atom (system:args) $x (str:concat $x "")))
(= (here $file) (str:join "/" ((system:entry-directory) $file)))
(= (fixture $file) (here (str:concat "../computed_kernel/files/" $file)))
(= (made $name) (let ($_tool $_program $_cetta $tmp) (arguments) (str:join "" ($tmp "/" $name ".ndjson"))))
(= (fail $why) (let $_ (println! (Failed $why)) (system:exit 1)))
(= (require $ok $why) (if $ok true (fail $why)))
(= (run $command $exit)
   (case (proc:run $command ())
     (((proc:result (proc:exited $rc) $_cause $out $err $_capture)
       (if (== $rc $exit) ($out $err) (fail (Exit $command $exit $rc $out $err))))
      ($other (fail (Execution $command $other))))))
(= (select $args $exit)
   (let ($tool $_program $_cetta $_tmp) (arguments) (run (cons $tool $args) $exit)))
(= (refuse $input $key $diagnosis)
   (let* (($path (made "absent")) (($_out $why) (select ($input $key $path) 1)))
     (require (and (>= (str:find-index $diagnosis $why) 0) (not (fs:exists $path))) ($key $why))))

(= (verdict $path $exit)
   (let* ((($_tool $program $cetta $_tmp) (arguments))
          (($out $err) (run ($cetta "--quiet" "--no-results" "--lang" "petta"
                                "tools/check_lean_export.metta" "--reader" "json" "--compact-input"
                                $program $path) $exit))
          ($_empty (require (== $err "") ($path $err)))
          ((Checked $answer $_asked $_computed (axioms $names) (aside ())) (sread $out)))
     ($answer $names)))
(= (check $path $records $decls $axioms)
   (let* (($n (size-atom (fs:read-lines $path))) ($seen (verdict $path 0)))
     (require (== ($n $seen) ($records ((Stated $decls) $axioms))) ($path $n $seen))))

; The declaration of first and the occurrence in second have different
; source IDs and spellings. The arbitrary data of an mdata node includes
; an unrelated name ID. Neither that row nor any extra assumption belongs.
(= (sparse)
   (let* (($lines (fs:read-lines (here "sparse.ndjson")))
          ($input (made "input")) ($second (made "second")) ($first (made "first"))
          ($_write (fs:write $input (str:join "\r\n" $lines)))
          (($table $_info) (select ("--table" $input "16" $second "thm:fresh" $first) 0))
          ($_order (require (== (fs:read-text $second) (str:join "\r\n" (without $lines 13))) KeptRows))
          ($_table (require (>= (str:find-index "10\tthm\t4\t1\t" $table) 0) (Table $table)))
          ($_one (check $first 10 2 ("P"))) ($_two (check $second 15 3 ("P")))
          ($_entry (refuse $input "14" "next declaration at 16"))
          ($_metric (refuse $input "bytes" "no positive bytes"))
          ($_reuse (select ($input "10" (made "new") "16" $second) 1))
          ($_intact (require (and (not (fs:exists (made "new")))
                                  (== (fs:read-text $second) (str:join "\r\n" (without $lines 13)))) Overwrite))
          ($_gone (fs:write $input (str:join "\n" (without $lines 9))))
          ($_missing (refuse $input "15" "requires absent declaration first"))
          ($_forward (fs:write $input (str:join "\n" (changed $lines ((13 "const" "name" 5000))))))
          ($_bad (refuse $input "16" "unknown or forward reference")))
     true))

; Substitute each theorem's type for its proof after extraction to keep
; the original row numbers, including any entries that are now unused.
(= (refused-proof $out $line $prior)
   (let $seen (verdict $out 1)
     (case $seen
       ((((Invalid $n $at (NotAdmitted $_what)) ("P"))
         (require (== ($n $at) ($prior $line)) ($line $seen)))
        ($_ (fail ($line $seen)))))))
(= (damaged $line $prior)
   (let* (($lines (str:split "\r\n" (fs:read-text (made "second"))))
          ($other (changed $lines (($line "thm" "value" 403))))
          ($out (made (str:number->string $line)))
          ($_write (fs:write $out (str:join "\r\n" $other))))
     (refused-proof $out $line $prior)))

; A syntactically complete invalid proof can itself be extracted. Its
; unused lambda and variable disappear. The earlier theorem remains.
(= (damaged-input)
   (let* (($lines (fs:read-lines (here "sparse.ndjson")))
          ($other (changed $lines ((10 "thm" "value" 403))))
          ($input (made "input")) ($out (made "wrong"))
          ($_write (fs:write $input (str:join "\n" $other)))
          ($_selection (select ($input "16" $out) 0))
          ($kept (without (without (without $other 13) 8) 6))
          ($_order (require (== (fs:read-text $out) (str:join "\n" $kept)) ChangedProof)))
     (refused-proof $out 8 1)))

; A genuine proof of N.congr_succ, closed at the same universe parameters,
; cannot stand in for the proof of N.zero_add. Only the last row changes.
(= (swapped-proof)
   (let* (($path (made "add")) ($out (made "swap"))
          ($_selected (select ((here "../metta_kernel/data/small.ndjson") "244" $path) 0))
          ($_right (check $path 190 5 ()))
          ($lines (fs:read-lines $path))
          ((JsonMatchesV1 ($prior)) (json:get-all (json:parse (index-atom $lines 166)) "thm"))
          ((JsonMatchesV1 ($proof)) (json:get-all $prior "value"))
          ($other (changed $lines ((190 "thm" "value" $proof))))
          ($_write (fs:write $out (str:join "\n" $other)))
          ($result (verdict $out 1)))
     (case $result
       ((((Invalid 4 190 (NotAdmitted $_what)) ()) true)
        ($_ (fail (SwappedProof $result)))))))

; Whole mutual and quotient packages, including the recursor equations
; and the implicit Eq requirement of Quot. Text needs its validity witness.
(= (sample ($file $key $n $d $axioms))
   (let* (($path (made $file)) ($input (fixture (str:concat $file ".ndjson")))
          ($_selected (select ($input $key $path) 0)))
     (check $path $n $d $axioms)))
(= (run-checks)
   (let* (($_pure (sparse)) ($_earlier (damaged 10 1)) ($_last (damaged 15 2)) ($_invalid (damaged-input))
          ($_swap (swapped-proof))
          ($text (fs:read-lines (fixture "text.ndjson")))
          ($_partial (fs:write (made "input") (str:join "\n" (without $text 209))))
          ($_missing (refuse (made "input") "272" "requires absent declaration String.ofList"))
          ($quot (fs:read-lines (fixture "axioms.ndjson")))
          ($_broken (fs:write (made "input") (str:join "\n" (without $quot 178))))
          ($_root (refuse (made "input") "186" "requires absent declaration Quot"))
          ($examples (("recursors" "group" 79 1 ()) ("axioms" "179" 124 5 ())
                      ("text" "texts" 269 16 ()) ("bytes" "bytes" 182 7 ())
                      ("numbers" "numbers" 110 5 ("P")) ("universes" "projections" 99 3 ())))
          ($results (map-atom $examples $sample (sample $sample))))
     (require (== $results (true true true true true true)) ($examples $results))))
!(case (collapse (run-checks))
   (((true) (system:write stdout "PASS Lean selection, complete proof bodies and independent Transform replay\n"))
    ($answer (fail (Results $answer)))))
