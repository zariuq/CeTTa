; The heap of the Python runtime on the PeTTa lane, in map spaces (the PeTTa
; extended profile's (new-space map replace)): objects numbered by id, each a
; map space of its rows, the operations those of the C runtime's heap
; (native/mutstore), argument for argument and answer for answer.
;
;   vec  : rows (INDEX ITEM), the indices 0 .. n-1 in order
;   omap : rows (KEY ORIGINAL VALUE), KEY the canonical key, in the order
;          the keys came; a held key keeps its original key and its place
;   rec  : rows (FIELD VALUE)
;   cell : one row (value VALUE)
;
; A heap is (py:heap OBJECTS ROOTS NEXT PENDING): OBJECTS a map space of
; rows (ID SPACE), ROOTS one of rows (NAME VALUE), NEXT one of the one row
; (next ID), the next id, PENDING one of the objects of an image not yet read,
; rows (ID KIND ITEMS) as heap:load takes them from the image; an object is
; made a space when it is first read or written, so a program pays only for
; the objects it uses.
!(import! &self python_stages)

; (a heap's parts are made first: a constructor's arguments are not evaluated)
(= (heap:new) (heap:made 0))
(= (heap:made $next)
   (let* (($objects (new-space map replace))
          ($roots (new-space map replace))
          ($counter (new-space map replace))
          ($_ (add-atom $counter (next $next)))
          ($pending (new-space map replace)))
     (py:heap $objects $roots $counter $pending)))

; The heap of an image (the image and lib-image stages' snapshots), its
; objects pending; an (Error ...) when the image cannot be read.
(= (heap:load $path)
   (case (__cetta_lib_pystage_image-rows $path)
     (((heap $next $roots $objects)
       (let* (($h (heap:made $next))
              ((py:heap $o $r $n $pending) $h)
              ($_1 (heap:add-rows $r $roots))
              ($_2 (heap:add-rows $pending $objects)))
         $h))
      ($error $error))))
(= (heap:close $h) ())

(= (heap:add-rows $space $rows)
   (foldl-atom $rows () $done $row (let $_ (add-atom $space $row) ())))
; The row of KEY taken away, by its key: a row of no value takes its place
; (the replace policy), and that row is removed, so the row's value is never
; compared (a NaN equals nothing, itself included).
(= (heap:remove-key $space $key)
   (let $_ (add-atom $space ($key heap:gone)) (remove-atom $space ($key heap:gone))))
(= (heap:clear $space)
   (foldl-atom (collapse (get-atoms $space)) () $done $row
     (let* (($key (car-atom $row)) ($_ (heap:remove-key $space $key))) ())))
(= (heap:first-or $xs $default) (if (== $xs ()) $default (car-atom $xs)))

; (a row add-atom or remove-atom takes is not evaluated: its parts are bound
; first)
(= (heap:next-id (py:heap $o $r $counter $p))
   (let* (($id (car-atom (collapse (match $counter (next $n) $n))))
          ($following (+ $id 1))
          ($_ (add-atom $counter (next $following))))
     $id))

; a new object: its id
(= (heap:alloc $h)
   (let* (($id (heap:next-id $h))
          ((py:heap $o $r $n $p) $h)
          ($s (new-space map replace))
          ($_ (add-atom $o ($id $s))))
     $id))

; object ID's space: made from the image when it is pending; (heap:absent ID)
; for an id no object has
(= (heap:space (py:heap $objects $r $n $pending) $id)
   (let $spaces (collapse (match $objects ($id $s) $s))
     (if (== $spaces ()) (heap:read-pending $objects $pending $id) (car-atom $spaces))))
(= (heap:read-pending $objects $pending $id)
   (let $found (collapse (match $pending ($id $kind $items) ($kind $items)))
     (if (== $found ()) (heap:absent $id)
       (let* ((($kind $items) (car-atom $found))
              ($s (new-space map replace))
              ($_1 (heap:fill $s $kind $items))
              ($_2 (add-atom $objects ($id $s)))
              ($_3 (heap:remove-key $pending $id)))
         $s))))
(= (heap:absent? $s) (case $s (((heap:absent $id) True) ($other False))))
; An operation on an id no object has answers as the C runtime's heap does:
; False or the default it is given where that heap answers one, else
; (Error (OPERATION ID) BadId).
(= (heap:bad-id $op $id) (Error ($op $id) BadId))
(= (heap:fill $s vec $items) (heap:fill-items $s $items))
(= (heap:fill $s cell ($v)) (add-atom $s (value $v)))
(= (heap:fill $s omap $rows) (heap:add-rows $s $rows))
(= (heap:fill $s rec $rows) (heap:add-rows $s $rows))
(= (heap:fill-items $s $items)
   (foldl-atom $items 0 $i $x (let $_ (add-atom $s ($i $x)) (+ $i 1))))
(= (heap:fill-n $s $i $n $v)
   (if (< $i $n) (let $_ (add-atom $s ($i $v)) (heap:fill-n $s (+ $i 1) $n $v)) ()))
; object ID's space for a write: made when no object has the id yet
(= (heap:space-made $h $id)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s)
         (let* (((py:heap $o $r $n $p) $h)
                ($t (new-space map replace))
                ($_ (add-atom $o ($id $t))))
           $t)
         $s)))

; ---------------------------------------------------------------- roots

(= (heap:root-get (py:heap $o $roots $n $p) $name $default)
   (heap:first-or (collapse (match $roots ($name $v) $v)) $default))
(= (heap:root-set (py:heap $o $roots $n $p) $name $value)
   (let $_ (add-atom $roots ($name $value)) True))

; ---------------------------------------------------------------- vectors

(= (heap:vec-new $h) (heap:alloc $h))
(= (heap:vec-from-list $h $items)
   (let $id (heap:alloc $h) (let $_ (heap:fill-items (heap:space $h $id) $items) $id)))
(= (heap:vec-filled $h $n $v)
   (let $id (heap:alloc $h) (let $_ (heap:fill-n (heap:space $h $id) 0 $n $v) $id)))
(= (heap:vec-len $h $id)
   (let $s (heap:space $h $id) (if (heap:absent? $s) (heap:bad-id heap:vec-len $id) (size $s))))
(= (heap:vec-get $h $id $i $default)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) $default
       (heap:first-or (collapse (match $s ($i $v) $v)) $default))))
(= (heap:vec-set $h $id $i $v)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) False
       (if (and (>= $i 0) (< $i (size $s))) (let $_ (add-atom $s ($i $v)) True) False))))
(= (heap:vec-push $h $id $v)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:vec-push $id)
       (let* (($n (size $s)) ($_ (add-atom $s ($n $v)))) (+ $n 1)))))
(= (heap:vec-pop $h $id $default)
   (let* (($s (heap:space $h $id)) ($n (if (heap:absent? $s) 0 (size $s))))
     (if (== $n 0) $default
       (let* (($i (- $n 1))
              ($v (car-atom (collapse (match $s ($i $x) $x))))
              ($_ (heap:remove-key $s $i)))
         $v))))
(= (heap:vec-reset $h $id $items)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:vec-reset $id)
       (let* (($_1 (heap:clear $s)) ($_2 (heap:fill-items $s $items))) (size-atom $items)))))
(= (heap:vec-to-list $h $id)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:vec-to-list $id) (collapse (match $s ($i $v) $v)))))

; ---------------------------------------------------------------- keyed containers

(= (heap:omap-new $h) (heap:alloc $h))
(= (heap:omap-len $h $id)
   (let $s (heap:space $h $id) (if (heap:absent? $s) (heap:bad-id heap:omap-len $id) (size $s))))
(= (heap:omap-get $h $id $key $default)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) $default
       (heap:first-or (collapse (match $s ($key $o $v) $v)) $default))))
(= (heap:omap-get-orig $h $id $key $default)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) $default
       (heap:first-or (collapse (match $s ($key $o $v) $o)) $default))))
; a held key keeps the original key it was first given, and its place
(= (heap:omap-put $h $id $key $original $value)
   (let* (($s (heap:space-made $h $id))
          ($kept (heap:first-or (collapse (match $s ($key $o $v) $o)) $original))
          ($_ (add-atom $s ($key $kept $value))))
     True))
(= (heap:omap-set $h $id $key $value) (heap:omap-put $h $id $key $key $value))
(= (heap:omap-del $h $id $key)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:omap-del $id)
       (let $rows (collapse (match $s ($key $o $v) ($key $o $v)))
         (if (== $rows ()) False (let $_ (heap:remove-key $s $key) True))))))
(= (heap:omap-clear $h $id)
   (let $s (heap:space $h $id) (if (heap:absent? $s) False (let $_ (heap:clear $s) True))))
(= (heap:omap-entries $h $id $head)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:omap-entries $id) (collapse (match $s ($k $o $v) ($head $o $v))))))
(= (heap:omap-keys $h $id)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:omap-keys $id) (collapse (match $s ($k $o $v) $o)))))
(= (heap:omap-values $h $id)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:omap-values $id) (collapse (match $s ($k $o $v) $v)))))
; the last entry, taken away: (HEAD ORIGINAL VALUE), or DEFAULT when none is
(= (heap:omap-pop-last $h $id $default $head)
   (let* (($s (heap:space $h $id)) ($rows (if (heap:absent? $s) () (collapse (get-atoms $s)))))
     (if (== $rows ()) $default
       (let* ((($k $o $v) (index-atom $rows (- (size-atom $rows) 1)))
              ($_ (heap:remove-key $s $k)))
         ($head $o $v)))))
; the keys (HEAD ARG1 X), in order
(= (heap:omap-bucket $h $id $head $arg1)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) (heap:bad-id heap:omap-bucket $id)
       (collapse (match $s (($head $arg1 $x) $o $v) ($head $arg1 $x))))))

; ---------------------------------------------------------------- records

(= (heap:rec-new $h) (heap:alloc $h))
(= (heap:rec-get $h $id $field $default)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) $default
       (heap:first-or (collapse (match $s ($field $v) $v)) $default))))
(= (heap:rec-set $h $id $field $value)
   (let $_ (add-atom (heap:space-made $h $id) ($field $value)) True))
(= (heap:rec-del $h $id $field)
   (let* (($s (heap:space $h $id)) ($vs (if (heap:absent? $s) () (collapse (match $s ($field $v) $v)))))
     (if (== $vs ()) False (let $_ (heap:remove-key $s $field) True))))

; ---------------------------------------------------------------- cells

(= (heap:cell-new $h $v)
   (let $id (heap:alloc $h) (let $_ (add-atom (heap:space $h $id) (value $v)) $id)))
(= (heap:cell-get $h $id $default)
   (let $s (heap:space $h $id)
     (if (heap:absent? $s) $default
       (heap:first-or (collapse (match $s (value $v) $v)) $default))))
(= (heap:cell-set $h $id $v) (let $_ (add-atom (heap:space-made $h $id) (value $v)) True))
