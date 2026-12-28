; A text that a form of a file runs is a part of the file: the file sees what it has brought,
; and that goes with the file if it fails.
!(import! &self (library lib_module))
(= (loads $space $file) (case (catch (import! $space $file)) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded))))
(row 0)
!(println! (run (loads &self import_fails/text)))
!(println! (after (collapse (match &self (row $n) $n)) (collapse (seven))))
!(println! (in a branch (collapse (hyperpose ((loads &self import_fails/text) 2)))))
!(println! (after (collapse (match &self (row $n) $n)) (collapse (seven))))
