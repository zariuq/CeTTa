; A let may bind a count in place of its collection only when nothing but its
; body reads the binder.  A body that returns its binder makes the binder its
; call's result, read by the collapse or call that consumes it.  Adding an
; equation while the body runs moves the rest of the body to goals planned
; one at a time, where that reader is only a pending goal or the answer.
(= (source) base)
(= (wrap $x) (got $x))
(= (load-returning-binder)
   (progn
     (let $done (add-atom &self (= (unrelated) added)) ())
     (let $rcs (collapse (source)) ())
     $rcs))
(= (load-reading-binder)
   (progn
     (let $done (add-atom &self (= (unrelated) added)) ())
     (let $rcs (collapse (source)) (size-atom $rcs))
     $rcs))
!(collapse (load-returning-binder))
!(wrap (load-returning-binder))
!(collapse (load-reading-binder))
; A let whose body appends its rows to a space may append them without
; building the list only when nothing else reads the binder; here the body's
; caller returns it, read through the cursor that runs the caller.
(= (append-returning-binder $s $items)
   (progn (let $rows (map-atom $items $x (w $x)) (add-atoms $s $rows)) $rows))
(= (append-under-case $items)
   (case $items (($ready
     (let* (($s (new-space)) ($stored (append-returning-binder $s $ready)))
       (Got $stored (collapse (get-atoms $s))))))))
!(let $s (new-space) (append-returning-binder $s (1 2)))
!(append-under-case (5 4))
