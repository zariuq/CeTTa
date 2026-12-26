; What does one definite and coherent view of a world cost?
!(import! &self minds)
(= (views) (minds:reflected 3))

; This world forbids whatever the agent believes, as long as something
; else is left. Three questions, eight views, seven changes: answer Q
; changes 2^Q times. No agent that ends lawful can do with fewer here.
!(minds:account (minds:play (minds:holding (views)) (minds:contrary (views)) 9))
; Whoever never changes anything ends up wrong.
!(minds:account (minds:play (minds:stubborn (False False False)) (minds:contrary (views)) 9))
; The same seven laws, seen by someone who does not decide but counts:
; how many lawful views say yes to question 2, out of how many. The
; share moves by 247/210 in all, although this world contradicts the
; agent above seven times. Shades of belief are cheap.
!(let (Play $steps $held) (minds:play (minds:holding (views)) (minds:contrary (views)) 7)
   (map-atom (range-atom 0 8) $n
     (minds:credence (views)
       (map-atom (range-atom 0 $n) $i (let (Tell $law) (index-atom $steps $i) $law)) 2)))
; Someone who says only what is shown never takes anything back. The
; contrary world waits for answers to all questions and waits in vain.
!(minds:account (minds:play (minds:shown (views)) (minds:contrary (views)) 9))
; Coins do not help against a world that looks at the answers.
!(minds:account (minds:play (minds:holding (minds:drawn 5 (views))) (minds:contrary (views)) 9))

; Two people share this world. One answers questions 0 and 1, the other
; 2 and 3, and laws may link all their answers. Apart each changes 1 + 2
; times. Together they change 15 times, and who goes first decides who
; pays: 3 and 12, or 12 and 3. If a lot decides, both pay 15/2 on
; average.
(= (asked-in $places)
   (map-atom (minds:reflected 4) $v (minds:project $places $v)))
!(map-atom ((0 1 2 3) (2 3 0 1)) $places
   (let (Account $all (Answers ($a $b $c $d)) $verdict)
        (minds:account (minds:play (minds:holding (asked-in $places))
                                   (minds:contrary (minds:reflected 4)) 15))
     ((One (+ $a $b)) (Other (+ $c $d)) $verdict)))

; What a bond costs is the shortest walk through everything that it
; leaves possible, counted in changed answers. Four people who must all
; agree have two ways: one step of four answers. Four people of whom an
; even number must say yes have eight ways, two answers apart: 14,
; although any three of them can answer as they like.
(= (cost $order)
   (let (Account (Views $steps) (Answers $each) $verdict)
        (minds:account (minds:play (minds:holding $order) (minds:contrary $order) 9))
     (Cost (foldl-atom $each 0 $sum $n (+ $sum $n)) $verdict)))
(= (evened $view)
   (let $odd (foldl-atom $view False $odd $b (if $b (not $odd) $odd))
     (union-atom $view ($odd))))
!(cost ((False False False False) (True True True True)))
!(cost (map-atom (minds:reflected 3) $v (evened $v)))

; They help against a world that does not look. It forbids three of the
; four views of two questions, in an order fixed in advance. Over all 24
; orders in which the agent may try the views it changes 26 times, that
; is 13/12 = 1/2 + 1/3 + 1/4 times on average, instead of 3 times.
(= (orders $xs)
   (if (== $xs ()) (())
     (foldl-atom $xs () $all $x
       (union-atom $all (map-atom (orders (filter-atom $xs $y (not (== $y $x)))) $o
                          (cons-atom $x $o))))))
(= (fixed) (minds:listed (map-atom ((False False) (True False) (False True)) $v
                            (Tell (minds:not-this $v)))))
!(foldl-atom (orders (minds:reflected 2)) (Changes 0 0) (Changes $sum $n) $order
   (let (Account (Views $k) $each $verdict)
        (minds:account (minds:play (minds:holding $order) (fixed) 4))
     (Changes (+ $sum $k) (+ $n 1))))

; Two specialists, one for each question, who never talk. The laws
; mention both questions, but what they leave possible is a product:
; the first answer is yes, the second is free.
(= (either) (Never ((0 False) (1 False))))
(= (or-not) (Never ((0 False) (1 True))))
!(minds:account (minds:play (minds:specialists 2 ((0) (1)))
   (minds:listed ((Tell (either)) (Tell (or-not)))) 3))
; With the first law alone they depend on each other, and fail.
!(minds:account (minds:play (minds:specialists 2 ((0) (1)))
   (minds:listed ((Tell (either)))) 3))

; Counting instead of deciding: how many lawful views say yes to the
; first question. The laws bar later yes-answers now on one side, now
; on the other; the share swings, while "no to everything" stays lawful.
(= (swings) ((Never ((0 True) (1 True))) (Never ((0 True) (2 True)))
             (Never ((0 False) (1 True))) (Never ((0 False) (2 True)))
             (Never ((0 False) (3 True))) (Never ((0 False) (4 True)))
             (Never ((0 True) (3 True))) (Never ((0 True) (4 True)))
             (Never ((0 True) (5 True))) (Never ((0 True) (6 True)))))
!(let $all (minds:reflected 7)
   (map-atom (0 2 6 10) $n
     (minds:credence $all (filter-atom (swings) $l
       (foldl-atom (range-atom 0 $n) False $yes $i
         (if $yes True (== $l (index-atom (swings) $i))))) 0)))

; A law that is taken back can bring an old view back.
!(minds:play (minds:holding (minds:reflected 1))
   (minds:listed ((Tell (Never ((0 False)))) (TakeBack 0) (Tell (Never ((0 True)))))) 4)
