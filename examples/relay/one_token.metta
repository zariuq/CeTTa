; One token, and more than one who waits for it. What can be said about
; the winner depends on who looks, on who decides, and on who else is
; around. All of it is shown by evidence that can be read again.
!(import! &self soup)
!(import! &self reach)

(= (race) (quote (Par (Send token 1) (Recv token (x. (Got ann x))) (Recv token (x. (Got bo x))))))
(= (may $observer $soup $sign) (soup:may (soup:rules) $observer $soup $sign 100))
(= (must $observer $soup $sign) (car-atom (soup:must (soup:rules) $observer $soup $sign 100)))

; Ann can win, and there is a run that shows it. That she wins is not
; certain; that somebody wins is. So a race that is open is no winner.
!(may (soup:named) (race) (Got ann 1))
!((must (soup:named) (race) (Got ann 1)) (must (soup:anonymous) (race) (Got 1)))
; Under a scheduler that has been named, the winner is certain as well.
!(soup:run (soup:rules) (fn next (car-atom next)) (race) 3)
!(soup:run (soup:rules) (fn next (index-atom next (- (size-atom next) 1))) (race) 3)

; Two who wait alike. Every run ends alike, and nobody can see who it
; was; but there are two meetings that could take place, and not one.
(= (twins) (quote (Par (Send token 1) (Recv token (x. (Got same x))) (Recv token (x. (Got same x))))))
!(size-atom (cdr-atom (soup:next (soup:rules) (twins))))
!((soup:meetings) (soup:parts (twins)))
!(must (soup:named) (twins) (Got same 1))

; Cy cannot win: here is everything that can happen, and cy is not in it.
; It holds for this soup. Beside an outsider who waits for cy the same
; evidence is refused, and cy can win.
!(reach:kind (may (soup:named) (race) (Got cy 1)))
(= (visited) (let* (($here (race)) ($all (quote (Recv token (x. (Got cy x)))))) (cons-atom Par ($here $all))))
!(let $old (may (soup:named) (race) (Got cy 1))
   (car-atom (soup:check (soup:rules) (soup:named) (visited) (Got cy 1) $old)))
!(reach:kind (may (soup:named) (visited) (Got cy 1)))

; The same race on a channel that only its members know. An outsider who
; spells the name in the same way waits for ever: nothing in these soups
; can be reached from outside, so what they never show is absent beside
; anybody. This is seen from the scope, and not from a promise.
(= (private-race)
   (quote (New (token. (Par (Send token 1) (Recv token (x. (Got ann x))) (Recv token (x. (Got bo x))))))))
(= (all-soups $soup) (map-atom (cdr-atom (reach:search (soup:map (soup:rules) (fn parts ())) (soup:opened $soup) (Sign None) 100))
                       (At $s $from) $s))
!((soup:sealed (all-soups (race))) (soup:sealed (all-soups (private-race))))
(= (beside $soup $outsider) (let $two ($soup $outsider) (cons-atom Par $two)))
!(reach:kind (may (soup:named) (beside (private-race) (quote (Recv token (x. (Got cy x))))) (Got cy 1)))
; Whoever is told the private name is no outsider any more.
(= (told) (quote (New (token. (Par (Send door token) (Send token 1) (Recv token (x. (Got ann x))))))))
!(reach:kind (may (soup:named) (beside (told) (quote (Recv door (t. (Recv t (x. (Got cy x))))))) (Got cy 1)))

; Whoever keeps the token can decide beforehand who will get it, and tell
; nobody. When the chosen one leaves, somebody else has to be chosen.
; (winners SOUP) are those who can get it in the next step. Each who
; leaves takes only itself away, so to decide is to hold one of several
; possible views, and the prices of the module minds hold here.
(= (waiting $names) (let $all (map-atom $names $n (at-the-token $n)) (cons-atom Par (cons-atom (quote (Send token 1)) $all))))
(= (at-the-token $n) (quote (Recv token (x. (Got $n x)))))
(= (winners $soup)
   (foldl-atom (cdr-atom (soup:next (soup:rules) $soup)) () $all $next
     (foldl-atom ((soup:named) (soup:parts $next)) $all $more $sign
       (let (Got $n $v) $sign (if (reach:member $n $more) $more (union-atom $more ($n)))))))
(= (names) (ann bo cy dov))
(= (but $xs $x) (filter-atom $xs $y (not (== $y $x))))
!(winners (waiting (names)))
!(map-atom (names) $n (let* (($left (winners (waiting (but (names) $n)))) ($rest (but (winners (waiting (names))) $n)))
                        (== (answers:values (reify (superpose $left))) (answers:values (reify (superpose $rest))))))
; One who only comes when another leaves breaks this. With arrivals the
; views do not run out, and nor do the changes.
(= (substitute) (quote (Par (Send token 1) (Recv token (x. (Got ann x))) (Send seat free) (Recv seat (s. (Recv token (x. (Got eve x))))))))
!((winners (substitute)) (reach:kind (may (soup:named) (substitute) (Got eve 1))))

; K tokens for N who wait, chosen beforehand and kept secret as an order.
; (moves K ORDER LEAVE) counts how many choices have to be made anew when
; these leave one after the other: over all orders, 26 for one token and
; four who wait (24 times 13/12), and 28 for two (24 times 7/6).
(= (chosen $k $order $here)
   (let (Taken $all) (foldl-atom $order (Taken ()) (Taken $t) $n
                       (if (if (reach:member $n $here) (< (size-atom $t) $k) False) (let $more (union-atom $t ($n)) (Taken $more)) (Taken $t)))
     $all))
(= (moves $k $order $leave)
   (let (Count $n $here)
        (foldl-atom $leave (Count 0 (names)) (Count $n $h) $x
          (let* (($rest (but $h $x)) ($old (chosen $k $order $h)) ($new (chosen $k $order $rest))
                 ($lost (size-atom (filter-atom $old $o (not (reach:member $o $new))))) ($sum (+ $n $lost)))
            (Count $sum $rest)))
     $n))
(= (orders $xs)
   (if (== $xs ()) (())
     (foldl-atom $xs () $all $x (union-atom $all (map-atom (orders (but $xs $x)) $o (cons-atom $x $o))))))
!((foldl-atom (orders (names)) 0 $sum $o (+ $sum (moves 1 $o (bo dov ann))))
  (foldl-atom (orders (names)) 0 $sum $o (+ $sum (moves 2 $o (bo dov)))))

; To take a permission away is not to forget. Without it nothing moves,
; and everything is still there; given again, the race goes on. What has
; been taken out of the soup does not come back with the permission.
!(bind! &hall (let $soup (race) (world:new ($soup))))
(= (allow) (let $rules (soup:exposed) (world:grant &hall (quote (Transform $rules)))))
!(bind! &first (allow))
!(world:revoke &hall &first)
!(propose &first)
!(world:facts &hall)
!(bind! &second (allow))
!(size-atom (cdr-atom (propose &second)))
; Bo leaves for good. The permission is the same, and one way is left.
!(bind! &door (world:grant &hall (quote (Transform ((step one) (native-binder lam) (collection Par bag flatten)
   (transform leave (take $process)
     (tell (= $process (Par (Recv token (x. (Got bo x))) (@rest $r))))
     (make (Par (@rest $r)))))))))
!(let (Offers $p) (propose &door) (commit &door $p))
!(world:facts &hall)
!(size-atom (cdr-atom (propose &second)))
!(let (Offers $p) (propose &second) (commit &second $p))
!(world:facts &hall)
