; What a file that fails leaves where an atom is there once, where a key has one value, and
; where the atoms have an order.
(= (loads $space $file) (case (catch (import! $space $file)) (((Error $_ (ImportUndoIncomplete $_ $_ $_)) half-undone) ((Error $_ $_) fails) ($_ loaded))))
(= (all $space) (collapse (get-atoms $space)))
(= (fill $space $atoms) (if (== $atoms ()) filled (let* ((($atom $rest) (decons-atom $atoms)) ($_ (add-atom $space $atom))) (fill $space $rest))))

; A set has a row once, and one that two have brought has two owners.
!(bind! &set (new-space set))
!(fill &set ((row 1) (row 2)))
!(println! (run 1 (loads &set import_fails/set_outer)))
!(println! (set (msort (all &set))))

; A key gets its old value back, unless another file has given it one meanwhile.
!(bind! &map (new-space map replace))
!(fill &map ((a 1) (b 1) (c 1) (d 1)))
!(println! (run 2 (loads &map import_fails/map_outer)))
!(println! (map (msort (all &map))))

; What was taken from a queue or a stack comes back to its place.
!(bind! &queue (new-space queue))
!(fill &queue ((job 1) (job 2) (job 3)))
!(println! (run 3 (loads &queue import_fails/queue_outer)))
!(println! (queue (all &queue) (space:queue:pop &queue)))
!(println! (run 4 (loads &queue import_fails/adds_jobs)))
!(println! (queue (all &queue)))
!(bind! &stack (new-space stack))
!(fill &stack ((job 1) (job 2) (job 3)))
!(println! (run 5 (loads &stack import_fails/stack_outer)))
!(println! (stack (all &stack) (space:stack:pop &stack)))
!(bind! &priority (new-space priority))
!(fill &priority ((2 b) (1 a) (3 c)))
!(println! (run 6 (loads &priority import_fails/priority_outer)))
!(println! (priority (msort (all &priority)) (space:priority:pop &priority)))

; An atom that names a space, or has variables, is the same one whoever has written it.
!(bind! &held (new-space set))
!(let $space (new-space) (add-atom &held (space $space)))
!(println! (run 7 (loads &held import_fails/held_outer)))
!(println! (held (msort (collapse (match &held ($name $_) $name)))))

; Who adds a row to a bag only if it is new there has brought nothing where it is not.
!(add-atom &bag (row 1))
!(println! (run 8 (loads &bag import_fails/only_if_new)))
!(println! (bag (all &bag)))
