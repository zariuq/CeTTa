; Library-prefixed reactive waiting and transform operations.
; Provides transform:await, transform:whenever, transform:choose, transform:else,
; transform:par, transform:waiting, transform:saturate, transform:drive and
; transform:agenda-stats without importing bare top-level waiting names
; (choose, else, par, await, whenever, waiting).

!(let $__tw_ia (new-space) (import! $__tw_ia interaction))
!(bind! &tw-internal-index (new-space))
!(bind! &tw-internal-tickets (new-space))
!(bind! &tw-internal-seq (new-space))
!(add-atom &tw-internal-seq (TwSeq 0))

; ---- internal helpers --------------------------------------------------------

(= (tw-internal:next-token)
   (let $cur (collapse (match &tw-internal-seq (TwSeq $n) $n))
     (let $n (if (== $cur ()) 0 (car-atom $cur))
       (let* (($next (+ $n 1))
              ($_1 (if (== $cur ()) () (remove-atom &tw-internal-seq (TwSeq $n))))
              ($_2 (add-atom &tw-internal-seq (TwSeq $next))))
         $next))))

(= (tw-internal:is-expr-with-head $atom $sym)
   (if (== (get-metatype $atom) Expression)
     (if (== $atom ()) False (== (car-atom $atom) $sym))
     False))

(= (tw-internal:map-normalize $items)
   (if (== $items ()) ()
     (let ($head $tail) (decons-atom $items)
       (cons-atom (tw-internal:normalize-firing $head)
                  (tw-internal:map-normalize $tail)))))

; Unquote quoted firings and rewrite nested transform:choose into the
; interaction kernel's data tag without defining bare choose in the caller.
(= (tw-internal:normalize-firing $firing)
   (if (tw-internal:is-expr-with-head $firing quote)
     (tw-internal:normalize-firing (car-atom (cdr-atom $firing)))
     (if (tw-internal:is-expr-with-head $firing transform:choose)
       (cons-atom choose (tw-internal:map-normalize (cdr-atom $firing)))
       (if (tw-internal:is-expr-with-head $firing choose)
         (cons-atom choose (tw-internal:map-normalize (cdr-atom $firing)))
         $firing))))

; Extract the home space from the first transform arm of a firing.
(= (tw-internal:first-space-raw $firing)
   (if (tw-internal:is-expr-with-head $firing quote)
     (tw-internal:first-space-raw (car-atom (cdr-atom $firing)))
     (if (or (tw-internal:is-expr-with-head $firing choose)
             (tw-internal:is-expr-with-head $firing transform:choose))
       (let $arms (cdr-atom $firing)
         (if (== $arms ()) &self (tw-internal:first-space-raw (car-atom $arms))))
       (if (tw-internal:is-expr-with-head $firing transform)
         (car-atom (cdr-atom $firing))
         &self))))

(= (tw-internal:resolve-home $firing)
   (let $raw (tw-internal:first-space-raw $firing)
     (if (is-space $raw) $raw (eval $raw))))

; Append an item to a non-empty expression list.
(= (tw-internal:snoc $list $item)
   (if (== $list ()) ($item)
     (let ($h $t) (decons-atom $list)
       (cons-atom $h (tw-internal:snoc $t $item)))))

(= (tw-internal:wrap-dest-items $dest $items)
   (if (== $items ()) ()
     (let ($h $t) (decons-atom $items)
       (cons-atom (cons-atom add-atom ($dest $h))
                  (tw-internal:wrap-dest-items $dest $t)))))

; Attach a post-commit retirement continuation to a parked once firing so that
; firing automatically removes its visible record from (transform:waiting SPACE).
(= (tw-internal:attach-retire-template $tpl $retire)
   (if (tw-internal:is-expr-with-head $tpl ,)
     (tw-internal:snoc $tpl $retire)
     (cons-atom , ($tpl $retire))))

(= (tw-internal:attach-retire-dest $dest $tpl $retire)
   (if (tw-internal:is-expr-with-head $tpl ,)
     (cons-atom , (tw-internal:snoc (tw-internal:wrap-dest-items $dest (cdr-atom $tpl)) $retire))
     (cons-atom , ((cons-atom add-atom ($dest $tpl)) $retire))))

(= (tw-internal:instrument-once-list $arms $retire)
   (if (== $arms ()) ()
     (let ($h $t) (decons-atom $arms)
       (cons-atom (tw-internal:instrument-once $h $retire)
                  (tw-internal:instrument-once-list $t $retire)))))

(= (tw-internal:instrument-once $norm $retire)
   (if (tw-internal:is-expr-with-head $norm choose)
     (cons-atom choose (tw-internal:instrument-once-list (cdr-atom $norm) $retire))
     (if (tw-internal:is-expr-with-head $norm transform)
       (let* (($after-head (cdr-atom $norm))
              ($space (car-atom $after-head))
              ($after-space (cdr-atom $after-head))
              ($sources (car-atom $after-space))
              ($after-sources (cdr-atom $after-space))
              ($tpl (car-atom $after-sources))
              ($rest (cdr-atom $after-sources)))
         (if (== $rest ())
           (cons-atom transform ($space $sources (tw-internal:attach-retire-template $tpl $retire)))
           (let $dest (car-atom $rest)
             (cons-atom transform ($space $sources (tw-internal:attach-retire-dest $dest $tpl $retire))))))
       $norm)))

; Remove strictly by unique ground integer $token so open variables in one
; rule's pattern can never unify with and delete an independent waiting rule.
(= (tw-internal:retire $token)
   (let $_ (collapse
             (match &tw-internal-tickets (tw:entry $token $ws $tid)
               (let* (($_1 (remove-atom $ws (WaitEntry $token $any)))
                      ($_2 (remove-atom &tw-internal-tickets (tw:entry $token $ws $tid))))
                 retired)))
     ()))

; Drop native tickets for any rule removed from its (transform:waiting SPACE) list,
; matching strictly by unique ground $token.
(= (tw-internal:sync-cancelled)
   (let $_ (collapse
             (match &tw-internal-tickets (tw:entry $token $ws $tid)
               (if (== (collapse (match $ws (WaitEntry $token $r) present)) ())
                 (let* (($_1 (__cetta_lib_interaction_agenda-drop (ia:ticket $tid)))
                        ($_2 (remove-atom &tw-internal-tickets (tw:entry $token $ws $tid))))
                   dropped)
                 kept)))
     ()))

(= (tw-internal:validate-arms $arms)
   (if (== $arms ()) True
     (let ($head $tail) (decons-atom $arms)
       (let $check (tw-internal:validate-firing $head)
         (if (== $check True) (tw-internal:validate-arms $tail) $check)))))

(= (tw-internal:validate-firing $norm)
   (if (tw-internal:is-expr-with-head $norm choose)
     (tw-internal:validate-arms (cdr-atom $norm))
     (if (tw-internal:is-expr-with-head $norm transform)
       (let* (($after-head (cdr-atom $norm))
              ($space (car-atom $after-head))
              ($after-space (cdr-atom $after-head))
              ($sources (car-atom $after-space))
              ($after-sources (cdr-atom $after-space))
              ($tpl (car-atom $after-sources))
              ($formed (__cetta_lib_interaction_formed $space $sources $tpl)))
         (case $formed
           ((True True)
            (true True)
            ((ia:refused $why) (Error transform (not-formed $why)))
            ($other $other))))
       (Error transform:whenever (not-a-firing $norm)))))

; ---- interaction kernel runner and agenda driver -----------------------------

(= (tw-internal:run $step)
   (case $step
     (((ia:need $m $e) (tw-internal:run (__cetta_lib_interaction_compute $m)))
      ($done $done))))

; Try a normalized firing (single transform or choose) on the PeTTa lane so
; returned continuations and data values carry native PeTTa representation.
(= (tw-internal:fire-arm $arm)
   (if (tw-internal:is-expr-with-head $arm transform)
     (let* (($after-head (cdr-atom $arm))
            ($raw-space (car-atom $after-head))
            ($space (if (is-space $raw-space) $raw-space (eval $raw-space)))
            ($after-space (cdr-atom $after-head))
            ($sources (car-atom $after-space))
            ($after-sources (cdr-atom $after-space))
            ($tpl (car-atom $after-sources))
            ($rest (cdr-atom $after-sources)))
       (if (== $rest ())
         (tw-internal:run (__cetta_lib_interaction_fire-lane petta $space $sources $tpl))
         (let* (($raw-dest (car-atom $rest))
                ($dest (if (is-space $raw-dest) $raw-dest (eval $raw-dest))))
           (tw-internal:run (__cetta_lib_interaction_fire-lane petta $space $sources $tpl $dest)))))
     (ia:done (Error transform (not-a-firing $arm)))))

(= (tw-internal:try-arms $arms)
   (if (== $arms ())
     (ia:done ia:none)
     (let* ((($head $tail) (decons-atom $arms))
            ($res (tw-internal:try-now $head)))
       (case $res
         (((ia:done ia:none) (tw-internal:try-arms $tail))
          ($other $other))))))

(= (tw-internal:try-now $norm)
   (if (tw-internal:is-expr-with-head $norm choose)
     (tw-internal:try-arms (cdr-atom $norm))
     (tw-internal:fire-arm $norm)))

(= (tw-internal:finish $done)
   (case $done
     (((ia:done (ia:fired $x)) (let $_ (tw-internal:drive 1000000) (eval $x)))
      ((ia:done ia:parked) (let $_ (tw-internal:drive 1000000) ()))
      ((ia:done ia:none) (empty))
      ((ia:done (ia:stuck $s)) (Error (ia:stuck $s) NotInterpretedHere))
      ((ia:done $error) $error)
      ($other $other))))

(: tw-internal:finish-else (-> %Undefined% Atom %Undefined%))
(= (tw-internal:finish-else $done $fallback)
   (case $done
     (((ia:done ia:none) (eval $fallback))
      ($other (tw-internal:finish $other)))))

(= (tw-internal:drive $budget)
   (let $_ (tw-internal:sync-cancelled)
     (if (__cetta_lib_interaction_agenda-enter ())
       (let $r (tw-internal:drain $budget)
         (let $_2 (__cetta_lib_interaction_agenda-leave ()) $r))
       ())))

(= (tw-internal:drain $budget)
   (if (<= $budget 0)
     ia:budget-exhausted
     (let $_ (tw-internal:sync-cancelled)
       (tw-internal:drain-on (tw-internal:run (__cetta_lib_interaction_agenda-step ())) $budget))))

(= (tw-internal:drain-on $done $budget)
   (case $done
     (((ia:done ia:quiescent) ia:quiescent)
      ((ia:done (ia:process $p))
       (let $_ (collapse (eval $p))
         (let $next (- $budget 1) (tw-internal:drain $next))))
      ((ia:done (ia:fired $x))
       (let $_ (collapse (eval $x))
         (let $next (- $budget 1) (tw-internal:drain $next))))
      ($other
       (let $next (- $budget 1) (tw-internal:drain $next))))))

; ---- public transform:* waiting surface --------------------------------------

(= (transform:waiting $space)
   (let $existing (collapse (match &tw-internal-index (tw:slot $space $ws) $ws))
     (if (== $existing ())
       (let $ws (new-space)
         (let $_ (add-atom &tw-internal-index (tw:slot $space $ws))
           $ws))
       (car-atom $existing))))

(= (transform:drive) (tw-internal:drive 1000000))
(= (transform:drive $budget) (tw-internal:drive $budget))
(= (transform:agenda-stats) (__cetta_lib_interaction_agenda-stats ()))

(: transform:await (-> Atom %Undefined%))
(= (transform:await $firing)
   (let* (($norm (tw-internal:normalize-firing $firing))
          ($first (tw-internal:try-now $norm)))
     (case $first
       (((ia:done ia:none)
         (let* (($token (tw-internal:next-token))
                ($retire-call (cons-atom tw-internal:retire ($token)))
                ($parked-firing (tw-internal:instrument-once $norm $retire-call))
                ($ticket (__cetta_lib_interaction_agenda-park once $parked-firing ())))
           (case $ticket
             (((ia:ticket $tid)
               (let* (($home (tw-internal:resolve-home $norm))
                      ($ws (transform:waiting $home))
                      ($rule (cons-atom transform:await ($firing)))
                      ($_1 (add-atom $ws (WaitEntry $token $rule)))
                      ($_2 (add-atom &tw-internal-tickets (tw:entry $token $ws $tid))))
                 ()))
              ($other $other)))))
        ($other (tw-internal:finish $other))))))

(: transform:whenever (-> Atom %Undefined%))
(= (transform:whenever $firing)
   (let* (($norm (tw-internal:normalize-firing $firing))
          ($valid (tw-internal:validate-firing $norm)))
     (if (== $valid True)
       (let $ticket (__cetta_lib_interaction_agenda-park always $norm ())
         (case $ticket
           (((ia:ticket $tid)
             (let* (($token (tw-internal:next-token))
                    ($home (tw-internal:resolve-home $norm))
                    ($ws (transform:waiting $home))
                    ($rule (cons-atom transform:whenever ($firing)))
                    ($_1 (add-atom $ws (WaitEntry $token $rule)))
                    ($_2 (add-atom &tw-internal-tickets (tw:entry $token $ws $tid)))
                    ($_3 (tw-internal:drive 1000000)))
               ()))
            ($other $other))))
       $valid)))

(: transform:choose (-> Atom %Undefined%))
(: transform:choose (-> Atom Atom %Undefined%))
(: transform:choose (-> Atom Atom Atom %Undefined%))
(: transform:choose (-> Atom Atom Atom Atom %Undefined%))
(= (transform:choose $a)
   (tw-internal:finish (tw-internal:try-now (tw-internal:normalize-firing $a))))
(= (transform:choose $a $b)
   (tw-internal:finish
     (tw-internal:try-arms
       ((tw-internal:normalize-firing $a)
        (tw-internal:normalize-firing $b)))))
(= (transform:choose $a $b $c)
   (tw-internal:finish
     (tw-internal:try-arms
       ((tw-internal:normalize-firing $a)
        (tw-internal:normalize-firing $b)
        (tw-internal:normalize-firing $c)))))
(= (transform:choose $a $b $c $d)
   (tw-internal:finish
     (tw-internal:try-arms
       ((tw-internal:normalize-firing $a)
        (tw-internal:normalize-firing $b)
        (tw-internal:normalize-firing $c)
        (tw-internal:normalize-firing $d)))))

(: transform:else (-> Atom Atom %Undefined%))
(= (transform:else $firing $fallback)
   (tw-internal:finish-else (tw-internal:try-now (tw-internal:normalize-firing $firing)) $fallback))

(: transform:par (-> Atom %Undefined%))
(: transform:par (-> Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: transform:par (-> Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(= (transform:par $a)
   (let $_ (__cetta_lib_interaction_spawn $a) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b)
   (let $_ (__cetta_lib_interaction_spawn $a $b) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c $d)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c $d) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c $d $e)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c $d $e) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c $d $e $f)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c $d $e $f) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c $d $e $f $g)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c $d $e $f $g) (let $_2 (tw-internal:drive 1000000) ())))
(= (transform:par $a $b $c $d $e $f $g $h)
   (let $_ (__cetta_lib_interaction_spawn $a $b $c $d $e $f $g $h) (let $_2 (tw-internal:drive 1000000) ())))

(: transform:saturate (-> %Undefined% Atom Number %Undefined%))
(= (transform:saturate $space $rules $fuel)
   (tf:saturate $space $rules $fuel))
