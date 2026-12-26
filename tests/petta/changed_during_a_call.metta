; A program may change while a call of it runs: a step imports a library, adds
; an equation or takes one away.  The calls that the running body still makes
; are answered by the equations that there are when they are made, also where
; the body belongs to a function specialized to the function it was given.
(= (each $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (each $do $more))))))
(= (load-at $k $x) (if (== $x $k) (import! &self (library lib_memo)) $x))

; An import in the middle of the list, and in the last step.
!(each (load-at 2) (1 2 3 4))
!(each (load-at 4) (1 2 3 4))

; A specialized function calls another one.
(= (each-in $do $lists)
   (case $lists ((() all-done) ((cons $list $more) (let $_ (each $do $list) (each-in $do $more))))))
!(each-in (load-at 2) ((1 2 3) (4 5)))

; An equation for another function, then one for the function that runs.
(= (teach-other $k $x) (if (== $x $k) (add-atom &self (= (other $y) $y)) $x))
!(each (teach-other 2) (1 2 3 4))
(= (teach-each $k $x) (if (== $x $k) (add-atom &self (= (each $do ()) also)) $x))
!(msort (collapse (each (teach-each 2) (1 2 3 4))))

; The only equation is taken away and another one put in its place.
(= (total $do $list)
   (case $list ((() 0) ((cons $x $more) (+ ($do $x) (total $do $more))))))
(= (redefine $k $x)
   (if (== $x $k)
       (let* (($_ (remove-atom &self (= (total $do $list)
                     (case $list ((() 0) ((cons $y $more) (+ ($do $y) (total $do $more))))))))
              ($_ (add-atom &self (= (total $do $list) 100))))
         $x)
       $x))
!(total (redefine 2) (1 2 3 4))

; Two calls of one specialized function are open when the program changes.
(= (sum $do $list)
   (case $list ((() 0) ((cons $x $more) (+ ($do $x) (sum $do $more))))))
(= (nested $k $list $x)
   (if (== $list ())
       (if (== $x $k) (let $_ (import! &self (library lib_memo)) $x) $x)
       (sum (nested $k ()) $list)))
!(sum (nested 2 (1 2 3)) (10 20))

; One name with two numbers of arguments.
(= (walk-to $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (walk-to $do $more))))))
(= (walk-to $do $list $end)
   (case $list ((() $end) ((cons $x $more) (let $_ ($do $x) (walk-to $do $more $end))))))
!(walk-to (load-at 2) (1 2 3))
!(walk-to (load-at 2) (1 2 3) end)
!(walk-to (load-at 3) (1 2 3))
!(walk-to (load-at 3) (1 2 3) end)

; An equation that the file adds after a call.
(= (visit $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (visit $do $more))))))
!(msort (collapse (visit (load-at 5) (1 2 3))))
(= (visit $do ()) also)
!(msort (collapse (visit (load-at 5) (1 2 3))))

; A library that calls its own function while it is loaded.
!(import! &self fixtures/called_while_loaded)
!(msort (collapse (walk (load-at 5) (1 2 3))))
!(msort (collapse (walk (stay loading) (1 2 3))))

; A payload calls the program's functions, and what it adds goes with it.
!(import! &self rhometta)
(= (teach-sum $k $x) (if (== $x $k) (let $_ (add-atom &self (= (sum $do ()) 100)) $x) $x))
!(sum (load-at 5) (1 2 3))
!(rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (collapse (sum (load-at 5) (1 2 3)))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))
!(rhometta:run
   (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval (msort (collapse (sum (teach-sum 2) (1 2 3))))))
            (rho:recv (rho:quote rho:nil) $y (rho:drop $y))))
!(collapse (sum (load-at 5) (1 2 3)))

; What a transaction adds stays when it succeeds and goes when it fails.
(= (steps $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (steps $do $more))))))
(= (teach-steps $k $x) (if (== $x $k) (add-atom &self (= (steps $do ()) also)) $x))
!(msort (collapse (transaction (let $_ (add-atom &self (known steps)) (steps (load-at 5) (1 2 3))))))
!(msort (collapse (steps (load-at 5) (1 2 3))))
!(collapse (transaction (let $_ (steps (teach-steps 2) (1 2 3)) (empty))))
!(msort (collapse (steps (load-at 5) (1 2 3))))
!(let $_ (transaction (steps (teach-steps 2) (1 2 3))) succeeded)
!(msort (collapse (steps (load-at 5) (1 2 3))))
