!(import! &self reach)
!(import! &self bonds)
!(import! &self theory)

; What can be said about processes that meet on channels.
;
; A soup is one term, written down with quote:
;   (Send C V)       offers the value V on the channel C
;   (Recv C (x. P))  waits there; it becomes P with the value for x
;   (New (c. P))     P with a channel c that nobody else knows
;   (Par P Q ...)    all of these beside each other
;   anything else    stands there to be seen, such as (Got ann 1)
; A value can be a process with a hole, (x. P), and a process can run it
; with @apply. The one thing that happens is that a message meets a
; receiver on its channel. The steps are those of the transform calculus,
; with its binders: a private channel keeps apart from another one of the
; same name, and it can be handed on as a value.
(= (soup:rules)
   (quote ((step one) (native-binder lam) (collection Par bag flatten) (context New 0 body) (context Par each)
     (rewrite comm (Par (Send $n $v) (Recv $n (x. (@apply $k x))) (@rest $r))
       ~> (Par (@apply $k $v) (@rest $r))))))

; That a private channel gets room for its neighbours is no event: it
; only moves the place where its name is known, and a name that is taken
; there already is changed. So it is done at once, in one order.
(= (soup:openings)
   (quote ((step one) (native-binder lam) (collection Par bag flatten) (context New 0 body) (context Par each)
     (rewrite to-a-message (Par (New (c. (@apply $p c))) (Send $n $v) (@rest $r))
       ~> (New (c. (Par (@apply $p c) (Send $n $v) (@rest $r)))))
     (rewrite to-a-receiver (Par (New (c. (@apply $p c))) (Recv $n $k) (@rest $r))
       ~> (New (c. (Par (@apply $p c) (Recv $n $k) (@rest $r)))))
     (rewrite to-another (Par (New (c. (@apply $p c))) (New (d. (@apply $q d))) (@rest $r))
       ~> (New (c. (Par (@apply $p c) (New (d. (@apply $q d))) (@rest $r))))))))
(= (soup:opened $soup)
   (case (soup:steps (soup:openings) $soup)
     (((Steps) $soup) (None $soup) ($next (soup:opened (index-atom $next 1))))))

; What one step of the calculus can lead to: (Steps SOUP ...), all of
; them, or None if it did not finish. soup:next is the same between
; opened soups.
(= (soup:steps $rules $soup)
   (let* (($state (cons-atom $soup ())) ($program (soup:roomy $rules)) ($found (transform:step $program "" $state))
          ($end (index-atom $found (- (size-atom $found) 1))))
     (case $end
       (((stepped (successors $n) (finished true))
          (let $all (foldl-atom $found () $list $part
                      (case $part (((successor $next) (union-atom $list ($next))) ($other $list))))
            (cons-atom Steps $all)))
        ($other None)))))
; One step among many parts may take more work than the calculus allows by
; default. A budget that the rules name is respected.
(= (soup:roomy $rules)
   (if (foldl-atom $rules False $yes $form (if $yes True (soup:headed $form budget))) $rules
     (union-atom $rules (quote ((budget 10000000))))))
(= (soup:next $rules $soup)
   (case (soup:steps $rules $soup)
     ((None None)
      ($next (let $all (foldl-atom (cdr-atom $next) () $list $s
                         (let $o (soup:opened $s) (if (reach:member $o $list) $list (union-atom $list ($o)))))
               (cons-atom Steps $all))))))

; The parts of a soup as they stand beside each other; a soup in a soup is
; one soup. Its private channels are shown as (Private 1), (Private 2) and
; so on: one number is one channel, and which number it has means nothing.
; So a soup must not use the word Private itself, nor Sign, which stands
; for what is seen.
(= (soup:parts $soup)
   (let* (($program (cons-atom $soup (quote ((native-binder lam) (collection Par bag flatten))))) ($found (transform:outcomes $program ""))
          ((outcome $flat) (index-atom $found 1)))
     (soup:shown $flat 1)))
(= (soup:shown $soup $k)
   (case (soup:steps (soup:showing $k) $soup)
     (((Steps) (case $soup (((Par) ()) ($term (if (soup:headed $term Par) (cdr-atom $term) (cons-atom $term ()))))))
      (None (NotShown $soup))
      ($next (soup:shown (index-atom $next 1) (+ $k 1))))))
(= (soup:showing $k)
   (quote ((step one) (native-binder lam) (collection Par bag flatten) (context Par each)
     (rewrite show (New (c. (@apply $p c))) ~> (@apply $p (Private $k))))))
(= (soup:taken $x)
   (if (== (get-metatype $x) Expression) (foldl-atom $x False $yes $y (if $yes True (soup:taken $y)))
     (if (== (get-metatype $x) Symbol) (if (== $x Private) True (== $x Sign)) False)))
; What an observer is told of a private channel is that it is one.
(= (soup:masked $x)
   (if (soup:headed $x Private) Private
     (if (== (get-metatype $x) Expression) (map-atom $x $y (soup:masked $y)) $x)))
(= (soup:headed $x $head)
   (if (== (get-metatype $x) Expression) (if (== $x ()) False (== (car-atom $x) $head)) False))

; Observers: functions from the parts of a soup to a tuple of signs.
; What stands there, but no message and no receiver:
(= (soup:named)
   (fn parts (let $signs (filter-atom parts $p
                           (not (if (soup:headed $p Send) True (if (soup:headed $p Recv) True (soup:headed $p New)))))
     (map-atom $signs $p (soup:masked $p)))))
; the same without its first field, so that nobody sees who has got it:
(= (soup:anonymous)
   (fn parts (map-atom ((soup:named) parts) $p
     (if (soup:headed $p (car-atom $p)) (let* (($head (car-atom $p)) ($rest (cdr-atom (cdr-atom $p)))) (cons-atom $head $rest)) $p))))
; how many meetings are possible now, each pair of a message and a receiver
; on one channel counted once, also if they look alike:
(= (soup:meetings)
   (fn parts (let $n (foldl-atom parts 0 $sum $p
                       (if (soup:headed $p Send)
                         (foldl-atom parts $sum $all $q
                           (if (if (soup:headed $q Recv) (== (index-atom $p 1) (index-atom $q 1)) False) (+ $all 1) $all))
                         $sum))
     ((Meetings $n)))))

; A soup as a map that has to be asked. Its places are the soups that can
; come of it, and the signs that an observer sees there: from each soup a
; road leads to (Sign X) for every sign X. So "X can be seen" is a walk,
; and "X can never be seen" is an exploration with all soups, both read
; by reach:check. If a step is not finished, the map says nothing.
(= (soup:map $rules $observer)
   (Asked (fn place
     (if (soup:headed place Sign) ()
       (case (soup:next $rules place)
         ((None Silence)
          ($steps (let $signs (map-atom ($observer (soup:parts place)) $x (Sign $x))
                    (union-atom (cdr-atom $steps) $signs)))))))))
(= (soup:may $rules $observer $soup $sign $budget)
   (if (soup:taken ($rules $soup)) (Refused Names)
     (reach:explore (soup:map $rules $observer) (soup:opened $soup) (Sign $sign) $budget)))
(= (soup:check $rules $observer $soup $sign $report)
   (if (soup:taken ($rules $soup)) (Rejected (Refused Names))
     (reach:check (soup:map $rules $observer) (soup:opened $soup) (Sign $sign) $report)))

; The same soup as an arena, for what is certain and what a scheduler can
; decide. The only one who acts is the scheduler: it chooses the next
; soup, and stops where none is left. For the group () a goal is Forced if
; it comes about whatever the scheduler does.
(= (soup:arena $rules $soup $budget)
   (case (reach:search (soup:map $rules (fn parts ())) (soup:opened $soup) (Sign None) $budget)
     (((Explored $a) (soup:arena-of $rules (cons-atom (index-atom $a 1) ())))
      ($search (case (reach:kind $search)
                 ((Explored (soup:arena-of $rules (map-atom (cdr-atom $search) (At $s $from) $s)))
                  ($other $search)))))))
(= (soup:arena-of $rules $soups)
   (Arena (scheduler) $soups
     (fn p (fn s (let $next (cdr-atom (soup:next $rules s)) (if (== $next ()) (Stop) $next))))
     (fn s (fn acts (let ($chosen) acts (if (== $chosen Stop) s $chosen))))))
(= (soup:shows $observer $sign)
   (fn s (foldl-atom ($observer (soup:parts s)) False $yes $x (if $yes True (== $x $sign)))))
(= (soup:must $rules $observer $soup $sign $budget)
   (let $arena (if (soup:taken ($rules $soup)) (Refused Names) (soup:arena $rules $soup $budget))
     (if (soup:headed $arena Arena) (bonds:forces $arena () (soup:shows $observer $sign) (soup:opened $soup)) $arena)))
(= (soup:check-must $rules $observer $soup $sign $budget $report)
   (let $arena (if (soup:taken ($rules $soup)) (Rejected (Refused Names)) (soup:arena $rules $soup $budget))
     (if (soup:headed $arena Arena)
       (bonds:check $arena () (soup:shows $observer $sign) (soup:opened $soup) $report) $arena)))

; A run under a given scheduler: a function from the next soups to one of
; them. What it leads to is so for this scheduler, and for no other.
(= (soup:run $rules $scheduler $soup $steps)
   (foldl-atom (range-atom 0 $steps) ((soup:opened $soup)) $run $i
     (case (soup:next $rules (index-atom $run (- (size-atom $run) 1)))
       (((Steps) $run) (None $run)
        ($next (let $chosen ($scheduler (cdr-atom $next)) (union-atom $run ($chosen))))))))

; A receiver supplies the compiled cost theory and both endpoints.
; A history is a tuple of (Hop NEXT DERIVATION). Each link must be a
; checked step of that very theory, not merely a valid derivation of
; some judgment. Count rule instances, not elapsed time or purse value;
; keep the assignments (including the funding witnesses) in order.
(= (soup:cost-history $program $from $to $hops $budget)
   (if (not (theory:budget $budget)) (Outside budget)
     (if (== $budget 0) (Pending budget)
       (soup:replay-history $program $from $to $hops $budget))))
(= (soup:replay-history $program $from $to $hops $budget)
     (if (not (soup:nonempty $hops)) (Rejected History)
       (if (not (theory:closed ($from $to $hops))) (Outside open)
         (case (foldl-atom $hops (At $from 0 ()) $state $hop
                 (case $state
                   (((At $s $cost $log) (soup:charge $program $s $cost $log $hop $budget))
                    ($failure $failure))))
           (((At $end $cost $log)
              (if (== $end $to) (History (Steps (size-atom $log)) (Inferences $cost) $log)
                (Rejected Endpoint)))
            ($failure $failure))))))
(= (soup:nonempty $xs)
   (if (== (get-metatype $xs) Expression) (not (== $xs ())) False))
(= (soup:charge $program $s $cost $log $hop $budget)
   (case $hop
     (((Hop $next $article)
        (let $claim (quote (step $s $next))
          (case (theory:inspect Cost $program $claim $article $budget Explain)
            (((Evidence Cost $goal $proof $table)
               (if (soup:headed $table instances)
                 (let* (($n (size-atom (cdr-atom $table)))
                        ($entry (quote ((Paid $s $next $table)))))
                   (At $next (+ $cost $n) (union-atom $log $entry)))
                 (Outside instances)))
             ($failure $failure)))))
      ($other (Rejected Hop)))))

; Whether nobody outside can take part: in all these soups each message
; and each receiver uses a private channel. This is read off the scopes,
; and a soup that uses the word Private itself is not sealed. What such a
; soup can never show it does not show beside anybody else either.
(= (soup:sealed $soups)
   (foldl-atom $soups True $ok $s
     (if (if $ok (not (soup:taken $s)) False)
       (foldl-atom (soup:parts $s) True $yes $p
         (if $yes (if (if (soup:headed $p Send) True (soup:headed $p Recv)) (soup:headed (index-atom $p 1) Private) True) False))
       False)))
