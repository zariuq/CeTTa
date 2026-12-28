; A file that fails takes back what it has written itself.  A file that it has loaded whole is
; loaded, whatever becomes of the one that wanted it.
(old 1)
(old 2)
(old 3)
(both 0)
(= (price $n) (* 2 $n))
(= (up $n) (+ $n 1))
(= (twice $f $n) ($f ($f $n)))
(= (loads $space $file) (case (catch (import! $space $file)) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded))))
(= (rows $name) (collapse (match &self ($name $n) $n)))
(= (shows $where)
   (let* (($old (msort (rows old))) ($outer (rows outer)) ($inner (rows inner)) ($both (msort (rows both))))
     (println! ($where old $old outer $outer inner $inner both $both))))
!(change-state! broken 1)

; The outer file brings rows and a function, takes a row and a function away, loads a file, a
; library and a module by a prefix, and fails.
!(println! (run 1 (loads &self import_fails/outer)))
!(shows after)
!(println! (its own function (collapse (from-outer 1)) and the one behind the fault (collapse (behind 1)) (get-metatype behind)))
!(println! (the function that it had an equation for (collapse (twice up 1))))
!(println! (the function that it had taken (collapse (price 3)) and that of the inner file (collapse (from-inner))))
!(println! (the library (collapse (str:find "abc" "b")) and the prefix (collapse (k:cost 3))))
; The module is loaded, and so is the inner file: neither says so again.
!(import-as! &self import_fails/module m)
!(println! (another prefix (collapse (m:cost 3))))
!(import! &self import_fails/inner)
!(shows again)

; It fails once more, and nothing adds up.
!(println! (run 2 (loads &self import_fails/outer)))
!(shows after)

; One that catches the fault of a file goes on, and keeps its own.
!(println! (run 3 (loads &self import_fails/goes_on)))
!(shows after)

; In a transaction that stands, and in one that doesn't.
!(println! (run 4 (transaction (loads &self import_fails/outer))))
!(shows after)
!(println! (run 5 (case (catch (transaction (progn (import! &other import_fails/inner) (/ 1 0)))) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded)))))
!(println! (other (collapse (get-atoms &other))))

; Into a space that the import makes: what the inner file has brought is there.
!(println! (run 6 (case (catch (import! &new import_fails/outer)) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded)))))
!(println! (new (msort (collapse (match &new (inner $n) (inner $n)))) (msort (collapse (match &new (both $n) (both $n)))) (msort (collapse (match &new (outer $n) (outer $n))))))

; And when nothing is broken any more, it is loaded.
!(change-state! broken 0)
!(println! (run 7 (loads &self import_fails/outer)))
!(shows after)
!(println! (its own function (collapse (from-outer 1)) and the last one (collapse (behind 1)) (get-metatype behind) and the equation (collapse (twice up 1)) prefix (collapse (k:cost 3))))

; What a module writes there itself, and what is copied from it, is not the file's.
!(let $space (new-space) (change-state! board $space))
!(println! (run 8 (let $space (get-state board) (loads $space import_fails/board))))
!(println! (board (let $space (get-state board) (msort (collapse (get-atoms $space))))))

; A file that has only given a prefix.
(= (calls $function $n) ($function $n))
!(println! (no prefix yet (calls p:cost 3)))
!(println! (run 9 (loads &self import_fails/prefix)))
!(println! (prefix (collapse (p:cost 3)) (collapse (calls p:cost 3))))

; A module that fails is not loaded.  The one that it has loaded is.
!(println! (run 10 (case (catch (import-as! &self import_fails/names n)) (((Error $_ $_) fails) ($_ loaded)))))
!(import-as! &self import_fails/says s)
!(println! (inner (collapse (s:inner)) and outer (collapse (n:s:inner))))

; An atom that was there keeps its place, however many there are: a take finds the oldest.
!(import! &self waiting)
(= (fill $n $to) (if (> $n $to) filled (let $_ (add-atom &many (job $n)) (fill (+ $n 1) $to))))
!(fill 2 5001)
!(println! (run 11 (loads &many import_fails/adds_jobs)))
!(println! (the oldest (collapse (once (transform &many (take (job $n)) $n)))))
