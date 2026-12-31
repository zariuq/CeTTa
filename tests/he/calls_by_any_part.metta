; Which equation answers a call can depend on any part of it: an argument,
; something inside an argument, or two arguments that have to be equal. Each
; function has more than eight equations, so a table chooses.

; The part inside the first argument decides. The numbers 1 and 1.0 are equal,
; so two equations fit (cake 1).
(= (cost (bread rye)) 4)
(= (cost (bread oat)) 5)
(= (cost (bread (with seeds))) 6)
(= (cost (tea green)) 2)
(= (cost (tea black)) 3)
(= (cost (tea (with milk))) 7)
(= (cost (cake 1)) 8)
(= (cost (cake 1.0)) 9)
(= (cost (cake "1")) 10)
(= (cost (cake (of (of $n)))) $n)
(= (price $thing) (cost $thing))
!(map-atom ((bread oat) (cake "1") (tea (with milk)) (cake (of (of 12)))) $x (price $x))
!(price (cake 1.0))
!(foldl-atom ((bread rye) (tea green) (bread (with seeds))) 0 $sum $x (+ $sum (price $x)))
!(collapse (price (tea white)))
!(collapse (price (bread (with milk))))

; Two or three equations fit some calls. Their order stays.
(= (role (person ann) $where) (guest $where))
(= (role (person bob) kitchen) cook)
(= (role (person bob) $where) (friend $where))
(= (role (person $who) kitchen) (helper $who))
(= (role (person eve) garden) gardener)
(= (role (dog $name) garden) (runner $name))
(= (role (dog rex) $where) (guard $where))
(= (role (cat $name) $where) (sleeper $where $name))
(= (role $anybody roof) nobody)
(= (role $same $same) mirror)
(= (roles $x $y) (let $r (role $x $y) (is $x $r)))
!(roles (person bob) kitchen)
!(roles (dog rex) garden)
!(roles (cat tom) roof)
!(roles (dog rex) (dog rex))
!(collapse (roles (person eve) kitchen))
!(collapse (roles (bird tweety) garden))
; The outer call still has answers when the inner one has given its last.
(= (pairs) (let $x (role (person bob) kitchen) (let $y (role (dog rex) garden) (with $x $y))))
!(pairs)
