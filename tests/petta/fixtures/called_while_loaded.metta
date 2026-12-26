; A library that calls a function of its own while it is loaded, before and
; after its last equation.
(= (walk $do $list)
   (case $list ((() done) ((cons $x $more) (let $_ ($do $x) (walk $do $more))))))
(= (stay $x $y) $x)
!(walk (stay loading) (1 2 3))
(= (walk $do ()) also)
!(collapse (walk (stay loading) (1 2 3)))
