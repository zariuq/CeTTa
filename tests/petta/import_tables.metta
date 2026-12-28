; A row that a file brings is a row like any other.  In the default profile tables follow
; the definitions alone, as in PeTTa on SWI-Prolog: the row leaves them as they are, as
; add-atom does, and so does a file that fails and takes its rows back.  Where tables follow
; the rows, too (--profile extended), each answer is that of the moment.
; What a file defines renews the tables in both.
!(import! &self (library lib_tabling))
(= (jobs $x) (collapse (match &self (job $n) $n)))
!(tabled (jobs $x))
!(add-atom &self (job 1))
!(println! (first-asked (jobs x)))
!(add-atom &self (job 3))
!(println! (after-a-row (jobs x)))
!(import! &self import_fails/more_jobs)
!(println! (after-a-file (jobs x)))
!(catch (import! &self import_fails/adds_jobs))
!(println! (after-one-that-fails (jobs x)))
!(import! &self import_fails/module)
!(println! (after-one-that-defines (jobs x)))
