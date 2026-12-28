; What a file does in a transaction is done by the file: it goes with the rest if the file
; fails.  What a file has brought that is loaded whole in one stays, and so does what another
; file has written there.
(= (loads $space $file) (case (catch (import! $space $file)) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded))))
(= (shows $when)
   (println! ($when (msort (collapse (match &there ($what $n) (if (== $what holds) (a space) ($what $n))))))))
!(add-atom &there (old 1))
!(add-atom &there (old 2))
!(println! (run 1 (loads &there import_fails/steps)))
!(shows after)
; It is loaded: it brings nothing once more.
!(import! &there import_fails/steps_whole)
!(shows again)
!(println! (run 2 (loads &there import_fails/steps)))
!(shows after)
