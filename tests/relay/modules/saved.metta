; A search can be stopped, saved, and restored elsewhere. The guest below
; defines box; the functions it is given come from a library that only
; writes box. Wherever the search stops, its copy answers as the search
; itself does, or the search is not saved.
!(import-as! &self boxes b)
!(bind! &guest (module:install (quote (Source
   (Record (= (box $x) (opened $x)))
   (Record (= (go $f) (amb ($f 1) ($f 2))))))))
(= (stopped $f $steps)
   (let* (($search (module:search &guest (go $f)))
          ($page (take $search 9 $steps))
          ($saved (work:freeze $search)))
     (case $saved
       ((protected protected)
        ($image (== (take (work:restore $image) 9) (take $search 9)))))))
(= (down-from $n) (if (== $n 0) () (cons-atom $n (down-from (- $n 1)))))
(= (among $x $all) (> (size-atom (filter-atom $all $y (== $y $x))) 0))
(= (outcomes $f)
   (let $all (map-atom (down-from 40) $steps (stopped $f $steps))
      (Outcomes (same (among True $all)) (other (among False $all)))))
!(outcomes (b:tagged))
!(outcomes (b:grown (fn x (+ x 1))))
!(outcomes (fn x (box (+ x 1))))
!(take (module:search &guest (go (b:tagged))) 9)
!(take (module:search &guest (go (fn x (box x)))) 9)
