; A policy sees only the next expression in each branch. Put the
; ordinary type checks first and the checks of proofs last.
!(import! &self relay (stage-order))
!(import! &self image)
(= (priority $code)
   (case $code
     (((type:check $x Nat) -1)
      ((type:check $p (Id $a $left $right)) 1)
      ($other 0))))
!(bind! &desk (new-space))
!(bind! &m (module:install (quote (Source))))
!(bind! &job (module:search &m (quote (amb
   (type:check (Refl zero) (Id Nat zero zero))
   (type:check zero Nat)
   (type:check zero (Sort 0))
   (type:check zero Nat)))))
!(take &job 1 1)
!(let $view (work:choices &job)
   (let* (($proposed (stage-order priority $view))
          ($_ (add-atom &desk (Proposal $proposed))))
      (map-atom $view ($state $ticket $code) (priority $code))))
!(bind! &plan (match &desk (Proposal $order) $order))
!(let (Order ($first $second $third $last)) &plan
   (let* (($before (work:choices &job))
          ($bad (work:select &job (Order ($first $second $third $first)))))
      (Test $bad (== $before (work:choices &job)))))
!(work:select &job &plan)
!(work:select &job &plan)
!(take &job 1)
; Save only the remainder. The original tickets have no standing in a
; copy. Both owners see the second copy of the successful Nat check.
!(bind! &saved (image:work &job))
!(bind! &copy (image:restore-work &saved))
!(work:select &copy (stage-order priority (work:choices &job)))
!(take &copy 5)
!(take &job 5)

; No code replacement can edit the addition around each number. Its
; actual waiting frames can still move, with a different visit order.
!(let* (($h (search (+ (amb 1 2 3) 20)))
        ($_ (take $h 1 2))
        ($view (work:choices $h))
        ((InFlight $id $next) (car-atom $view))
        ($denied (work:replace $h $id 0))
        ($plan (stage-order (fn n (- 0 n)) $view))
        ($ok (work:select $h $plan)))
    (Visit $denied $ok (take $h 4)))

; Suspending the left arm has already delivered one result. A new
; order applies just to the runnable alternatives, leaving the input
; obligation for the original caller.
!(let* (($h (search (amb (+ $x 2) ready 1 4 3)))
        ($_ (work:schedule $h dfs))
        ($page (take $h 1))
        ($before (work:obligations $h))
        ($order (stage-order (fn n (- 0 n)) (work:choices $h)))
        ($placed (work:select $h $order))
        ($next (take $h 4))
        ($woken (work:input $h $x 40)))
   (Wake $page (size-atom $before) $placed $next $woken (take $h 1)))

; Staging a live write has no effect on the Space. Run just the blue
; proposal once, then retire the remaining red proposal.
!(let* (($h (work:live (amb (add-atom &self red) (add-atom &self blue))))
        ($_ (work:schedule $h dfs))
        ($_ (take $h 1 1))
        ($view (work:choices $h))
        ($plan (stage-order (fn x (case x (((add-atom $where blue) -1) ($other 2)))) $view))
        ($copy (work:freeze $h))
        ($ok (work:select $h $plan))
        ($before (count (reify (match &self blue yes))))
        ($page (take $h 1))
        ($stop (work:cancel $h))
        ($blue (count (reify (match &self blue yes))))
        ($red (count (reify (match &self red yes)))))
   (Delivery $copy $ok $before $page $stop $blue $red))
