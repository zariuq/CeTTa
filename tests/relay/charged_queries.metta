; A nested module call returns one number. The same owner visits four
; equal arguments, including a duplicate answer, across page boundaries.
!(bind! &calc (module:install (quote (Source
    (Record (= (cost $m)
       (if (< $m 2) $m (+ (cost (- $m 1)) (cost (- $m 2))))))
    (Record (= (weigh $k) (cost (+ 2 $k))))))))
(= (probe $i $n) (let (Answers ($v)) (module:query &calc (quote (weigh $n))) (At $i $v)))
; Visit the second occurrence with an independently chosen allowance.
; Its pending instructions and the cost of finishing are visible too.
(= (inspect-row $budget)
   (let* (($owner (work:live (let $i (amb 1 2 2 3) (probe $i 3))))
          ($_order (work:schedule $owner dfs))
          ($a (take $owner 1 100000))
          ($w (work:transfer $owner))
          ($b (take $w 1 $budget))
          ($seen (work:view $w))
          ($next (work:choices $w))
          ($c (take $w 4 100000))
          ($done (work:view $w))
          ($_end (work:cancel $w)))
      (Cut $budget $a $b $seen $next $c $done)))

!(bind! &work (work:live (let $i (amb 1 2 2 3) (probe $i 3))))
!(work:schedule &work dfs)
!(work:view &work)
!(take &work 1 100000)
!(work:view &work)
!(bind! &moved (work:transfer &work))
!(work:view &work)
!(take &moved 1 100000)
!(work:view &moved)
!(take &moved 3 100000)
!(work:view &moved)
