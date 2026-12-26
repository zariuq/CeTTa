!(import! &self pattern)

; What one definite and coherent view of a world costs.
;
; Yes/no questions 0, 1, 2, ... A view is a tuple of answers. An answer
; may be left open as Undecided. A law (Never ((Q B) ...)) forbids
; answering all of these questions so.
; A source speaks in steps, counted from 0: (Tell LAW), (TakeBack N) for
; what the earlier step N told, or Quiet. What step N will tell later
; cannot be taken back in advance, and the same law told twice stands
; until both steps are taken back. Whatever is not such a step tells
; nothing and takes nothing back; minds:account names it. An agent is a
; function from the laws that stand to a view; a source is a function
; from the steps so far to a function from the present view to the next
; step.

(= (minds:member $x $xs) (foldl-atom $xs False $yes $y (if $yes True (== $x $y))))
(= (minds:holds $view (Never $pattern))
   (foldl-atom $pattern False $free ($q $b)
     (if $free True (not (== (index-atom $view $q) $b)))))
(= (minds:lawful $laws $view)
   (foldl-atom $laws True $ok $law (if $ok (minds:holds $view $law) False)))
(= (minds:not-this $view)
   (Never (map-atom (range-atom 0 (size-atom $view)) $q ($q (index-atom $view $q)))))

; The laws that stand, each with the number of its step: told, and not
; taken back later.
(= (minds:standing-at $steps)
   (foldl-atom (range-atom 0 (size-atom $steps)) () $laws $i
     (let $step (index-atom $steps $i)
       (if (minds:step $step)
         (case $step
           (((Tell $law) (union-atom $laws (($i $law))))
            ((TakeBack $n) (filter-atom $laws $told (not (== (index-atom $told 0) $n))))
            ($quiet $laws)))
         $laws))))
(= (minds:standing $steps)
   (map-atom (minds:standing-at $steps) ($i $law) $law))

; What comes from outside is looked at before it is used. Its shape is
; tested first, so that a variable is not taken for what it could become.
(= (minds:number $n) (if (== (% $n 1) 0) (>= $n 0) False))
(= (minds:every $xs $test)
   (if (== (get-metatype $xs) Expression)
     (foldl-atom $xs True $ok $x (if $ok ($test $x) False)) False))
(= (minds:step $step)
   (if (pattern:closed $step)
     (case $step
       ((Quiet True)
        ((TakeBack $n) (minds:number $n))
        ((Tell (Never $pattern))
           (minds:every $pattern
             (fn x (case x ((($q $b) (if (minds:number $q) (minds:member $b (True False)) False))
                            ($other False))))))
        ($other False)))
     False))

; All views of the first M questions, so that neighbours differ in one
; answer: forwards after an even place, backwards after an odd one.
(= (minds:reflected $m)
   (if (== $m 0) (())
     (let (Turn $views $even)
          (foldl-atom (minds:reflected (- $m 1)) (Turn () True) (Turn $all $forward) $view
            (let $two (if $forward (False True) (True False))
              (Turn (union-atom $all (map-atom $two $b (union-atom $view ($b))))
                    (not $forward))))
       $views)))

; Coins as data: a seed gives an order of the views. The world does not
; see the seed.
(= (minds:drawn $seed $views)
   (minds:draw (% (+ (* 1103515245 $seed) 12345) 2147483648) $views ()))
(= (minds:draw $coin $left $order)
   (if (== $left ()) $order
     (let* (($i (% (// $coin 65536) (size-atom $left)))
            ($pick (index-atom $left $i))
            ($rest (filter-atom $left $v (not (== $v $pick)))))
       (minds:draw (% (+ (* 1103515245 $coin) 12345) 2147483648)
                    $rest (cons-atom $pick $order)))))

; Agents. minds:holding gives the first lawful view of an order: with
; minds:reflected it changes answer Q at most 2^Q times. Specialists
; look at one group of questions each and never talk to each other.
(= (minds:first $order $laws)
   (foldl-atom $order None $found $view
     (if (== $found None) (if (minds:lawful $laws $view) (Some $view) None) $found)))
(= (minds:holding $order)
   (fn laws (case (minds:first $order laws) (((Some $view) $view) (None (car-atom $order))))))
(= (minds:stubborn $view) (fn laws $view))
(= (minds:specialists $m $groups)
   (let $views (minds:reflected $m)
     (fn laws
       (let $lawful (filter-atom $views $v (minds:lawful laws $v))
         (map-atom (range-atom 0 $m) $q
           (minds:answer-of $q (minds:group $groups $q) $m $lawful))))))
(= (minds:group $groups $q)
   (foldl-atom $groups ($q) $mine $group (if (minds:member $q $group) $group $mine)))
(= (minds:project $group $view) (map-atom $group $q (index-atom $view $q)))
(= (minds:answer-of $q $group $m $lawful)
   (let $choice (foldl-atom (minds:reflected (size-atom $group)) None $found $part
                  (if (== $found None)
                    (if (foldl-atom $lawful False $yes $v
                          (if $yes True (== (minds:project $group $v) $part))) $part None)
                    $found))
     (if (== $choice None) False
       (foldl-atom (range-atom 0 (size-atom $group)) False $b $i
         (if (== (index-atom $group $i) $q) (index-atom $choice $i) $b)))))

; How likely each answer is if all lawful views are equally likely:
; (YES ALL) counts, never rounded. (0 0) if the laws contradict each
; other, which is no answer at all.
(= (minds:credence $views $laws $q)
   (foldl-atom $views (0 0) ($yes $all) $view
     (if (minds:lawful $laws $view)
       ((if (index-atom $view $q) (+ $yes 1) $yes) (+ $all 1)) ($yes $all))))

; An agent that says only what is shown: the answer on which all lawful
; views agree, and otherwise Undecided. It takes no answer back as long
; as some view is lawful.
(= (minds:shown $views)
   (fn laws
     (map-atom (range-atom 0 (size-atom (car-atom $views))) $q
       (let ($yes $all) (minds:credence $views laws $q)
         (if (== $yes $all) (if (== $all 0) Undecided True)
           (if (== $yes 0) False Undecided))))))

; Sources. The contrary one waits for a view without open questions, and
; forbids it as long as another lawful view is left.
(= (minds:contrary $views)
   (fn steps (fn view
     (if (minds:member Undecided view) Quiet
       (let $laws (minds:standing steps)
         (if (foldl-atom $views False $yes $v
               (if $yes True (if (== $v view) False (minds:lawful $laws $v))))
           (if (minds:lawful $laws view) (Tell (minds:not-this view)) Quiet)
           Quiet))))))
(= (minds:listed $list)
   (fn steps (fn view
     (let $n (size-atom steps)
       (if (< $n (size-atom $list)) (index-atom $list $n) Quiet)))))

; A play keeps everything that was said: the steps of the source and the
; views of the agent, one more than there are steps.
(= (minds:play $agent $source $rounds)
   (let $first ($agent ())
     (foldl-atom (range-atom 0 $rounds) (Play () ($first)) (Play $steps $views) $n
       (let* (($view (index-atom $views $n))
              ($said (($source $steps) $view))
              ($now (union-atom $steps ($said))))
         (Play $now (union-atom $views (($agent (minds:standing $now)))))))))

; Sources that see something. A glance is a function from the views held
; so far, the present one last, to a signal. The source gets its own
; steps and all signals up to now; nothing else tells it what is held.
(= (minds:last $xs) (index-atom $xs (- (size-atom $xs) 1)))
(= (minds:sealed) (fn views Nothing))
(= (minds:glance $label) (fn views ($label (minds:last views))))
(= (minds:late $rounds $glance)
   (fn views
     (let $n (- (size-atom views) $rounds)
       (if (> $n 0) ($glance (map-atom (range-atom 0 $n) $i (index-atom views $i))) Nothing))))
(= (minds:signals $glance $views)
   (map-atom (range-atom 0 (size-atom $views)) $n
     ($glance (map-atom (range-atom 0 (+ $n 1)) $i (index-atom $views $i)))))

; A play before such a source.
(= (minds:watched $agent $source $glance $rounds)
   (let $first ($agent ())
     (foldl-atom (range-atom 0 $rounds) (Play () ($first)) (Play $steps $views) $n
       (let* (($seen (minds:signals $glance $views))
              ($said (($source $steps) $seen))
              ($now (union-atom $steps ($said))))
         (Play $now (union-atom $views (($agent (minds:standing $now)))))))))

; The hunter excludes a view that may be the one that is held, as long as
; another lawful view is left. $fits says whether a signal fits a view.
; It waits while the last signal tells nothing about anything that is left.
(= (minds:hunter $views $fits)
   (fn steps (fn seen
     (let* (($laws (minds:standing steps))
            ($left (filter-atom $views $v (minds:lawful $laws $v))))
       (if (> (size-atom $left) 1)
         (let $suspects (filter-atom $left $v (($fits (minds:last seen)) $v))
           (if (== $suspects ()) Quiet
             (let $first (car-atom $suspects) (Tell (minds:not-this $first)))))
         Quiet)))))
; The same source with patience: it speaks only after it has been quiet
; for so many rounds. Whoever sees late needs that: until then the signal
; may be about a view that its own last law has already ended.
(= (minds:patient $rounds $source)
   (fn steps (fn seen
     (let* (($n (size-atom steps)) ($from (if (> $n $rounds) (- $n $rounds) 0)))
       (if (foldl-atom (range-atom $from $n) True $ok $i (if $ok (== (index-atom steps $i) Quiet) False))
         (($source steps) seen) Quiet)))))
(= (minds:any-view) (fn signal (fn view True)))
(= (minds:same-label $label) (fn signal (fn view (== signal ($label view)))))

; A mind that remembers only what it holds. When that is lost it draws
; again, with coins that it has not used before: $draw is a function from
; the views that are left to one of them.
(= (minds:redraw $views $draw)
   (fn laws
     (minds:drawing $views $draw laws 0 ($draw $views))))
(= (minds:drawing $views $draw $laws $n $held)
   (if (== $n (size-atom $laws)) $held
     (let $told (map-atom (range-atom 0 (+ $n 1)) $i (index-atom $laws $i))
       (if (minds:lawful $told $held) (minds:drawing $views $draw $laws (+ $n 1) $held)
         (let* (($left (filter-atom $views $v (minds:lawful $told $v)))
                ($new ($draw $left)))
           (minds:drawing $views $draw $laws (+ $n 1) $new))))))

; Public slots. A view stands in its slot as long as it is possible, and
; an emptied slot gets the first possible view that stands in none, if
; there is one. So everybody can work out what the slots show from what
; is known to all, and a mind that keeps the number of its slot to itself
; has all the cover that so many views can give. $possible is a function
; from a view to True or False. A slot is (Slot VIEW) or Free.
(= (minds:refill $views $possible $slots)
   (foldl-atom (range-atom 0 (size-atom $slots))
     (map-atom $slots $s (case $s (((Slot $v) (if ($possible $v) $s Free)) ($none Free))))
     $now $i
     (if (== (index-atom $now $i) Free)
       (case (foldl-atom $views Free $found $v
               (if (== $found Free)
                 (if (if ($possible $v) (not (minds:member (Slot $v) $now)) False) (Slot $v) Free)
                 $found))
         (((Slot $v) (minds:put $now $i (Slot $v))) ($none $now)))
       $now)))
(= (minds:put $xs $i $x)
   (map-atom (range-atom 0 (size-atom $xs)) $j (if (== $j $i) $x (index-atom $xs $j))))
(= (minds:free $n) (map-atom (range-atom 0 $n) $i Free))
; The slots after these laws, one law after the other.
(= (minds:slots $views $n $laws)
   (foldl-atom (range-atom 0 (+ (size-atom $laws) 1)) (minds:free $n) $slots $k
     (let $told (map-atom (range-atom 0 $k) $i (index-atom $laws $i))
       (minds:refill $views (fn v (minds:lawful $told v)) $slots))))
; What the first slot in this order shows that is not free.
(= (minds:own $slots $order)
   (foldl-atom $order Free $mine $i (if (== $mine Free) (index-atom $slots $i) $mine)))
; The mind behind the slots: only its order of the slots is private.
(= (minds:behind $views $n $order)
   (fn laws
     (case (minds:own (minds:slots $views $n laws) $order) (((Slot $v) $v) ($none (car-atom $views))))))
; A source that excludes what a slot shows. No order of the slots is
; better for it than another one, so it takes the first one in use.
(= (minds:at-slots $views $n)
   (fn steps (fn seen
     (let* (($laws (minds:standing steps)) ($left (filter-atom $views $v (minds:lawful $laws $v))))
       (if (> (size-atom $left) 1)
         (let (Slot $v) (minds:own (minds:slots $views $n $laws) (range-atom 0 $n)) (Tell (minds:not-this $v)))
         Quiet)))))

; A group that hides nothing: $m members stand at possible views, spread
; as evenly as can be, and move only when they must. The answer lists
; where each of them stands.
(= (minds:crowd $places $v) (foldl-atom $places 0 $n $p (if (== $p (At $v)) (+ $n 1) $n)))
(= (minds:spread $views $possible $places)
   (foldl-atom (range-atom 0 (size-atom $places))
     (map-atom $places $p (case $p (((At $v) (if ($possible $v) $p Nowhere)) ($none Nowhere))))
     $now $i
     (if (== (index-atom $now $i) Nowhere)
       (case (foldl-atom $views Nowhere $best $v
               (if ($possible $v)
                 (case $best (((At $b) (if (< (minds:crowd $now $v) (minds:crowd $now $b)) (At $v) $best))
                              ($none (At $v))))
                 $best))
         (((At $v) (minds:put $now $i (At $v))) ($none $now)))
       $now)))

; Why a view was given up at step N of a watched play: which law it was, or
; Nothing if the view still was lawful; what the source had been shown,
; among how many views it could look for the present one, and among how
; many if it had been shown nothing.
(= (minds:why (Play $steps $views) $glance $fits $all $n)
   (let* (($before (map-atom (range-atom 0 $n) $i (index-atom $steps $i)))
          ($held (index-atom $views $n))
          ($left (filter-atom $all $v (minds:lawful (minds:standing $before) $v)))
          ($seen (minds:last (minds:signals $glance (map-atom (range-atom 0 (+ $n 1)) $i (index-atom $views $i)))))
          ($suspects (filter-atom $left $v (($fits $seen) $v))))
     (if (== $held (index-atom $views (+ $n 1))) (Kept $held)
       (let* (($law (index-atom $steps $n)) ($told (minds:standing (union-atom $before ($law))))
              ($why (if (minds:lawful $told $held) Nothing $law)) ($few (size-atom $suspects)) ($many (size-atom $left)))
         (Gave-up $held (Because $why) (Shown $seen) (One-of $few) (If-sealed-one-of $many))))))

; What a play cost, counted from its record alone: changes of the whole
; view, changes of each answer, and whether the last view is lawful. If
; not, one law that it breaks, or that asks more than the view answers.
; A view with open questions is lawful if some way to answer them is.
(= (minds:view $m $view)
   (if (minds:every $view (fn b (minds:member b (True False Undecided))))
     (== (size-atom $view) $m) False))
; The first of these that fails a test, as (Wrong X), or Fine. What was
; found stays inside the tag, whatever it looks like.
(= (minds:wrong $xs $test)
   (foldl-atom $xs Fine $found $x (if (== $found Fine) (if ($test $x) Fine (Wrong $x)) $found)))
(= (minds:asks-more (Never $pattern) $m)
   (foldl-atom $pattern False $yes ($q $b)
     (if $yes True (not (minds:member $q (range-atom 0 $m))))))
(= (minds:completed $view $laws)
   (foldl-atom (minds:reflected (size-atom $view)) False $yes $whole
     (if $yes True
       (if (foldl-atom (range-atom 0 (size-atom $view)) True $ok $q
             (if $ok (minds:member (index-atom $view $q) (Undecided (index-atom $whole $q))) False))
         (minds:lawful $laws $whole) False))))
(= (minds:verdict $laws $view)
   (let $one (foldl-atom $laws Lawful $verdict $law
               (if (== $verdict Lawful)
                 (if (minds:asks-more $law (size-atom $view)) (Unanswered $law)
                   (if (minds:holds $view $law) Lawful (Breaks $law)))
                 $verdict))
     (if (== $one Lawful)
       (if (minds:member Undecided $view)
         (if (minds:completed $view $laws) Lawful NoCompletion) Lawful)
       $one)))
(= (minds:account (Play $steps $views))
   (if (== (get-metatype $steps) Expression)
     (if (== (get-metatype $views) Expression)
       (let $n (size-atom $steps)
         (if (== (size-atom $views) (+ $n 1))
           (let* (($last (index-atom $views $n))
                  ($m (if (== (get-metatype $last) Expression) (size-atom $last) 0)))
             (case (minds:wrong $steps (fn x (minds:step x)))
               (((Wrong $step) (Malformed (Step $step)))
                (Fine (case (minds:wrong $views (fn v (minds:view $m v)))
                        (((Wrong $view) (Malformed (View $view)))
                         (Fine (minds:cost $steps $views $n $m))))))))
           (Malformed (Steps $n) (Views (size-atom $views)))))
       (Malformed (Views $views)))
     (Malformed (Steps $steps))))
(= (minds:cost $steps $views $n $m)
   (let* (($moves (filter-atom (range-atom 0 $n) $i
                    (not (== (index-atom $views $i) (index-atom $views (+ $i 1))))))
          ($each (map-atom (range-atom 0 $m) $q
                   (size-atom (filter-atom $moves $i
                     (not (== (index-atom (index-atom $views $i) $q)
                              (index-atom (index-atom $views (+ $i 1)) $q))))))))
     (Account (Views (size-atom $moves)) (Answers $each)
       (minds:verdict (minds:standing $steps) (index-atom $views $n)))))
