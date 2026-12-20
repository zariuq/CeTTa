; Discover routes through a changing graph. Two observations of the same
; edge yield two answer occurrences, including in a recursive query.
!(import! &self tmetta)
!(bind! &roads (new-space))
!(bind! &jobs (new-space))
!(bind! &results (new-space))
!(add-atom &roads (edge oak pine))
!(add-atom &roads (edge oak pine))
!(add-atom &roads (edge pine elm))
!(add-atom &roads (edge oak ash))

(= (via $from)
   (match &roads (, (edge $from $mid) (edge $mid $to)) (path $from $mid $to)))
!(via oak)

; The graph in this example is acyclic.
(= (reachable $from) (match &roads (edge $from $to) $to))
(= (reachable $from)
   (let $next (match &roads (edge $from $to) $to)
      (reachable $next)))
!(reachable oak)
!(count (reify (reachable oak)))
!(answers:sorted (reachable oak))

; A service request is a resource. Knowledge of a road survives the answer.
(= (serve $jobs $roads $results)
   (transform $jobs
     (, (take (request $from $to))
        (read $roads (edge $from $mid))
        (read $roads (edge $mid $to)))
     (route $from $mid $to) $results))
!(add-atom &jobs (request oak elm))
!(reflect (serve &jobs &roads &results))
!(count (serve &jobs &roads &results))
!(get-atoms &results)
!(count (reify (get-atoms &roads)))

; Holding the equation leaves it inspectable. Removing it changes the
; next call. Evaluating a saved copy of the body is a separate choice.
!(let* (($rule (hold (= (destination) elm)))
        ($_ (add-atom &self $rule))
        ($body (match &self (= (destination) $v) $v))
        ($first (destination))
        ($_ (remove-atom &self $rule))
        ($second (destination))
        ($saved (run $body)))
   (Report $first $second $saved))

; Both delays start before the edits. Only the first has a value yet.
; Saving the body saves (shade), whose meaning can still change.
(= (color) (shade))
(= (shade) red)

!(let* (($world (equations:snapshot &self))
        ($body (match &self (= (color) $rhs) $rhs)))
   (delay $early (color)
     (delay $late (color)
       (let* (($first (force $early))
              ($_ (transform &self (take (= (color) (shade))) (= (color) blue)))
              ($_ (transform &self (take (= (shade) red)) (= (shade) green)))
              ($again (force $early))
              ($live (color))
              ($saved (run $body))
              ($later (force $late))
              ($old (equations:reduce $world $body))
              ($chain (equations:reduce $world (color))))
         (Report $first $again $live $saved $later $old $chain)))))

; Retrying the second edit with its old premise leaves green in place.
!(count (transform &self (take (= (shade) red)) (= (shade) wrong)))
!(shade)

; Private names reopen per call. Aliases within one equation stay aliases.
(= (pigment $x) $x)
(= (same $x $x) yes)
!(let* (($world (equations:snapshot &self))
        ($a (equations:reduce $world (pigment red)))
        ($b (equations:reduce $world (pigment blue)))
        ($c (equations:reduce $world (same red blue)))
        ($d (equations:reduce $world (same red red))))
   (Report $a $b $c $d))

; The saved equations can describe writes without performing them.
(= (write-me) (add-atom &self touched))
!(let $world (equations:snapshot &self) (equations:reduce $world (write-me)))
!(count (reify (match &self touched leaked)))

(= (tone) red)
(= (tone) red)
!(let* (($world (equations:snapshot &self))
        ($_ (remove-atom &self (hold (= (tone) red))))
        ($live (count (reify (tone))))
        ($_ (remove-atom &self (hold (= (tone) red))))
        ($now (tone))
        ($then (equations:reduce $world (tone))))
   (Report $live $now $then))

; Retaining the equations leaves every choice available on every read.
; Sharing a computation correlates its two uses within a branch.
(= (coin) red)
(= (coin) blue)
!(let $world (equations:snapshot &self)
   (let* (($a (equations:reduce $world (coin)))
          ($b (equations:reduce $world (coin)))) (Pair $a $b)))
!(delay $cell (coin) (Pair (run (force $cell)) (run (force $cell))))
