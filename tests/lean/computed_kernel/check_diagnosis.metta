; Ask for an incompatible witness before ordinary admission. A successful
; admission normally skips this question and could mask an erroneous refusal.
; Run with PROGRAM CETTA for the controls, or PROGRAM CETTA FILE for an export.
!(import! &self "../../../lib/lean_session.metta")
!(import! &self "../statements/changes.metta")
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(bind! &diagnosis:queries (new-state 0))
!(bind! &diagnosis:deferred (new-state 0))
(= (statement:computed Probe $question $levels $variables)
   (statement:computed Session $question $levels $variables))
(= (statement:tell Probe $sentence)
   (let true (case $sentence
               (((publish $_c $m) (diagnosis:query $m))
                ($_ true)))
     (statement:tell Session $sentence)))
(= (diagnosis:query $m)
   (let* (($n (get-state &diagnosis:queries)) ($_ (change-state! &diagnosis:queries (+ $n 1)))
          ($cap (get-state &checker:second-budget)))
     (case (lean-session:probe-witness $m $cap)
       ((answered (statement:refuse WitnessMismatch))
        (refused true)
        (undecided true)
        (needs-obligations true)
        (incomplete (let $_more (change-state! &diagnosis:deferred (+ 1 (get-state &diagnosis:deferred))) true))
        ($other (statement:refuse (UnfinishedProbe $other)))))))
(= (diagnosis:check $source)
   (let* (((cons $argument $_args) (system:args))
          ($program (checker:definition (str:concat $argument "")))
          ($_ (change-state! &diagnosis:queries 0))
          ($_reset (change-state! &diagnosis:deferred 0))
          ((Checked $v $_asked $_computed $_axioms $_aside) (lean-session:check-by Probe $program $source)))
     (Probed (get-state &diagnosis:queries) (deferred (get-state &diagnosis:deferred)) $v)))
!(lean-session:use-reader "json")
!(case (system:args)
   ((($_p $_exe $file) (let $_ (println! (diagnosis:check (File (str:concat $file "")))) (system:exit 0)))
    ($_ true)))

; The family may ignore an argument. An index may itself be a proof.
!(test (let (Probed $n $_deferred $verdict) (diagnosis:check (File "files/fibers.ndjson"))
         ((> $n 0) $verdict))
       (true (Stated 15)))
; A true proposition with the incorrect witness must trigger the probe.
!(test (let* (($lines (fs:read-lines "files/fibers.ndjson"))
              ($wrong (changed $lines ((203 "thm" "value" 53))))
              ((Probed $_n $_deferred (Refused $_count $line $reason)) (diagnosis:check (Lines $wrong))))
         ($line $reason))
       (203 WitnessMismatch))
; Deliberately too little work to answer a probe. Every declaration
; still needs its ordinary answer, even with no help from this search.
!(test (let* (($cap (get-state &checker:second-budget))
              ($_low (change-state! &checker:second-budget 1))
              ((Probed $_n (deferred $k) $v) (diagnosis:check (File "files/fibers.ndjson")))
              ($_reset (change-state! &checker:second-budget $cap)))
         ((> $k 0) $v))
       (true (Stated 15)))

; Export Witnesses.lean with Lean 4.38.0-rc1, selecting Witnesses.wrapped,
; Witnesses.one, Witnesses.again, Witnesses.other and Witnesses.unit in order.
(= (diagnosis:edit $changes)
   (let* (($lines (fs:read-lines "files/witnesses.ndjson"))
          ($input (changed $lines $changes))
          ((Probed $_ (deferred 0) $v) (diagnosis:check (Lines $input))))
     $v))
; Replacing the named proof by its body preserves the statement.
!(test (diagnosis:edit ((208 "app" "arg" 147))) (Stated 47))
; The proofs of 0 = 0 and 1 = 1 are not interchangeable.
!(test (diagnosis:edit ((218 "thm" "value" 147))) (Refused 9 218 WitnessMismatch))
; Use the proof instead of a function, or pass an argument of the wrong type.
!(test (diagnosis:edit ((208 "app" "fn" 147))) (Refused 8 209 WitnessMismatch))
!(test (diagnosis:edit ((226 "app" "arg" 158))) (Refused 10 227 WitnessMismatch))
!(test (diagnosis:edit ((225 "app" "arg" 157))) (Refused 10 227 WitnessMismatch))
; Equality of proofs and equality of numbers instantiate Eq at different levels.
!(test (diagnosis:edit ((227 "thm" "type" 157))) (Refused 10 227 WitnessMismatch))
; At zero the two multiplications coincide. At one they differ.
!(test (diagnosis:edit ((1161 "thm" "type" 649))) (Refused 46 1161 WitnessMismatch))
