; An import that uses io runs beside rules that address io requests to named spaces:
; resolving a space name before taking the request table's turn avoids a lock-order hang.
!(import! &self waiting)
!(import! &self io)

!(bind! &ga (new-space))
!(bind! &gb (new-space))
!(bind! &gc (new-space))
!(bind! &oa (new-space))
!(bind! &ob (new-space))
!(bind! &oc (new-space))

!(whenever (transform &ga (take (imp $k))
             (let $sp (new-space)
               (let $_ (import! $sp ../parts/io_loop)
                 (if (> $k 1) (let $n (- $k 1) (add-atom &ga (imp $n))) (add-atom &oa done-a))))))

!(whenever (transform &gb (take (ops $k))
             (let* (($door (atom_concat &d_ $k))
                    ($alt (atom_concat &a_ $k))
                    ((io:pending $id) (io:submit (timer:after 60000) $door))
                    ($_ (io:forward $id $alt))
                    ($_ (io:cancel $id $alt)))
               (if (> $k 1) (let $n (- $k 1) (add-atom &gb (ops $n))) (add-atom &ob done-b)))))

!(whenever (transform &gc (take (ret $k))
             (let* (($door (atom_concat &r_ $k))
                    ((io:pending $id) (io:submit (timer:after 0) $door))
                    ($_ (io:sleep 1))
                    ($_ (transaction (io:cancel $id $door))))
               (if (> $k 1) (let $n (- $k 1) (add-atom &gc (ret $n))) (add-atom &oc done-c)))))

!(progn (add-atom &ga (imp 10)) (add-atom &gb (ops 200)) (add-atom &gc (ret 30)))
!(println! (imported-beside-io (collapse (get-atoms &oa)) (collapse (get-atoms &ob)) (collapse (get-atoms &oc))))
