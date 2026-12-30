; A detached producer has already finished. Read its messages on standard
; input in issue order. Only the checker reads the export or admits a fact.
; The source index advances even when a proof cites the same term twice.
!(import! &self "lean_check.metta")

(= (witness:next (Reading $i) $_goal)
   (let* (($text (system:read-line))
          (false (== $text end_of_file))
          ((cons $witness ()) (collapse (catch (parse $text)))))
     (Next $witness (Reading (+ $i 1)))))

; This interface accepts a complete transcript, without a verdict line.
; An unconsumed message is a protocol failure. It says nothing about the
; validity of the export.
(= (stream-check:read $policy $export)
   (case (check:file $export)
     (((Lines $lines)
       (let* (($answer (check:with-policy $policy $lines (Reading 0)))
              ($end (system:read-line)))
         (if (== $end end_of_file) $answer (Failed TrailingWitness))))
      ($unread (Failed $unread)))))

(= (stream-check:main-with $policy $export)
   (check:say (collapse (catch (stream-check:read $policy $export)))))
