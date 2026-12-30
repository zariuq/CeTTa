!(include "score_program.metta")

; The grant protects this request and any child it pulls. The public
; response carries a guarded operation for each new request.
(= (live:watch $grant $ticket $request)
   (let* (($owner (work:live (App $request start)))
          ($access (work:watch $owner $grant $ticket))
          ($answer (if (== $access watching) (take $owner 1) $access))
          ($_release (work:cancel $owner)))
     (case $answer
       (((Page ($reply) complete) $reply)
        ((Page () complete) (Residual outside-fragment))
        ($other $other)))))

; Retain the declarations actually sent, including the arithmetic
; operations, and distinguish them from unrelated additions.
(= (live:signature $names)
   (filter-atom (cdr-atom (type:declarations)) (: $k $_body)
      (foldl-atom $names False $seen $name (or $seen (== $k $name)))))

; Capture the entire successful local check, including the read of
; the live equations. The receiving theory and the grant are outside
; this pure check and are tested separately on each visit.
(= (live:inspect $name $old $law)
   (case (plan:read &self $name)
     (((Body $now)
        (if (not (== $old $now)) (Changed Body)
          (case $law
            ((Direct Checked)
             ((Proof $rhs $T $p $names $before)
                (if (== $before (live:signature $names))
                  (plan:local $name $now $rhs $T $p)
                  (Changed Declarations)))
             ($other $other)))))
      ($other $other))))

(= (live:pin $name $old $law $owner $theorem)
   (let $reads (search (live:inspect $name $old $law))
     (case (take $reads 2)
       (((Page (Checked) complete) (Pinned $reads $law $owner $theorem))
        ($reply (let $_ (work:cancel $reads) (Ordinary $reply)))))))

(= (live:check-reads $reads $owner $theorem)
   (if (== (lean:same-declaration $theorem (lean:theorem $owner "factor")) True)
      (case (work:revalidate $reads)
        ((current Checked) (revalidated Checked) ($_ Recheck)))
      (Changed Receiver)))

(= (live:current (Basis $name $old $access))
   (case $access
     (((Pinned $reads $law $owner $theorem)
        (case (live:check-reads $reads $owner $theorem)
           ((Recheck (live:inspect $name $old $law)) ($status $status))))
      ($_ (live:inspect $name $old $access)))))

; A conservative read miss can survive every future request. The owner
; may replace its old read history after a fresh successful check.
; Existing readers keep their own tickets and can still use live:inspect.
(= (live:refresh $method)
   (case $method
     (((Method (Basis $name $old (Pinned $reads $law $owner $theorem)) $plain $fast)
        (case (live:check-reads $reads $owner $theorem)
          ((Checked (Kept $method))
           (Recheck
            (case (live:pin $name $old $law $owner $theorem)
              (((Pinned $new $_law $_owner $_theorem)
                (let* (($_ (work:cancel $reads))
                       ($basis (Basis $name $old (Pinned $new $law $owner $theorem))))
                  (Rechecked (Method $basis $plain $fast))))
               ((Ordinary (Page ($why) complete)) (Withheld $why))
               ($why (Withheld $why)))))
           ($why (Withheld $why)))))
      ($_ (Withheld NoProof)))))

(= (live:prepare $file $goal $page $grant $ticket)
   (live:watch $grant $ticket
     (fn start (live:reader (live:install $file $goal $page) $grant $ticket))))

; The owner can keep a single method and issue several independent
; readers. No worker, ticket or caller's view is part of the method.
(= (live:install $file $goal $page)
   (let* (((Request $f $rhs) (plan:request $goal))
          ((Body $body) (plan:read &self $f))
          ($ordinary (module:install (plan:ordinary $body)))
          ((Offer $law $module)
            (case (plan:permission &self $file $f $body $rhs $page)
              (((Received $owner $theorem $names)
                 (let* (((Page ((Proved (Definition $T $p))) $_) $page)
                        ($before (live:signature $names)))
                   (Offer (live:pin $f $body (Proof $rhs $T $p $names $before) $owner $theorem)
                          (module:install (plan:factored $body $rhs)))))
               ($why (Offer $why none)))))
          ($basis (Basis $f $body $law)))
     (Method $basis $ordinary $module)))

; Only the owner holds the method. Issue a new reader under the given
; proposal. Every request still checks the current equation before use.
(= (live:issue $method $grant $ticket)
   (live:watch $grant $ticket
     (fn start (live:reader $method $grant $ticket))))

(= (live:reader (Method $basis $ordinary $module) $grant $ticket)
   (Ready (fn request
     (live:dispatch $basis $ordinary $module $grant $ticket request))))

; A complete bag has no observable intermediate dispatches. Select its
; installed code under the grant, evaluate in the private module and
; recheck both the grant and the selected definitions before delivery.
; A paged request keeps its own fair cursor and work accounting.
(= (live:dispatch $basis $ordinary $module $grant $ticket $request)
   (case (live:watch $grant $ticket
           (fn start (live:serve $basis $ordinary $module $grant $ticket $request)))
     (((QueryBag $mode $chosen $guard $input)
        (let $answer (module:query $chosen (quote (measure $input)))
           (live:watch $grant $ticket
             (fn send (case (live:current $guard)
                        ((Checked (Whole $mode $answer))
                         ($why (Withheld $why))))))))
      ($reply $reply))))

; A new request may fall back to the current equation. A partially
; consumed stream cannot switch equations in the middle.
(= (live:select (Basis $name $old $access) $ordinary $module $observer)
   (let* (($direct (Basis $name $old Direct))
          ($basis (Basis $name $old $access))
          ($guard (if (== $observer Work) $direct $basis)))
     (case (live:current $guard)
       ((Checked (if (== $observer Work) (Selected Original $ordinary $direct)
                  (Selected (plan:route $name) $module $basis)))
        ((Changed Body)
          (case (plan:read &self $name)
            (((Body $now) (Selected (Ordinary (Changed Body))
                           (module:install (plan:ordinary $now)) (Basis $name $now Direct)))
             ($why $why))))
        ((Residual $why) (Residual $why))
        ((Ordinary $why) (Selected (Ordinary $why) $ordinary $direct))
        ($why (Selected (Ordinary $why) $ordinary $direct))))))

; Changing the work of a list traversal can also change the order
; of a fair stream. Share only for complete results and their snapshots.
(= (live:observer $basis $op $observer)
   (case $basis
     (((Basis $_name (Traverse $_base $_step) $_law)
        (if (or (== $op Query) (== $op Emit)) $observer Work))
      ($_ $observer))))

(= (live:serve $basis $ordinary $module $grant $ticket $request)
   (case $request
     ((Current (live:current $basis))
      (($op $observer $request-data)
        (case (plan:data $request-data)
          ((Empty (Residual expected-natural))
           ($input
             (if (not (or (== $observer Results) (== $observer Work)))
               (Residual unsupported-observer)
               (case (live:select $basis $ordinary $module (live:observer $basis $op $observer))
                 (((Selected $mode $chosen $guard)
                    (case $op
                       ((Open (live:start $guard $grant $ticket $mode $chosen $input))
                        (Project (live:project $guard $grant $ticket $mode $chosen $input))
                        (Query (QueryBag $mode $chosen $guard $input))
                        (Emit (plan:emit $mode (module:inspect $chosen) $input))
                     ($_ (Residual unknown-request)))))
               ($why $why))))))))
      ($_ (Residual unknown-request)))))

(= (live:start $guard $grant $ticket $mode $module $input)
   (live:attach $guard $grant $ticket $mode
     (module:search $module (quote (measure $input)))))

(= (live:attach $guard $grant $ticket $mode $work)
   (case (work:watch $work $grant $ticket)
     ((watching (Started $mode (fn request (live:visit $guard $work request))))
      ($denied (let $_ (work:cancel $work) $denied)))))

; Pull one occurrence from a fair producer. The depth-first client
; handles it before requesting the next, even on an infinite source.
(= (live:rows $producer)
   (case (take $producer 1)
      (((Page () complete) (empty))
       ((Page ($cut) complete) (quote $cut))
       ((Page ($cut) more) (amb (quote $cut) (live:rows $producer)))
       ($other (quote (Unfinished $other))))))

(= (live:score $module $mode $body $row)
   (case $row
     (((Cut $l $r)
        (let* (((Answers ($i)) (module:query $module (quote (len $l))))
               ((Answers ($j)) (module:query $module (quote (len $r))))
               ($arg (if (== $mode ThroughSum)
                       (let (Answers ($total)) (module:query $module (quote (+ $i $j)))
                         $total)
                       (case $body
                         (((Traverse $_base $_step)
                           (let (Answers ($x)) (module:query $module
                               (quote (scan-list (join-parts $r $l)))) $x))
                          ($_ (plan:term Direct $body $i $j))))))
               ((Answers ($score)) (module:query $module (quote (weigh $arg)))))
          (quote (At $i $score))))
      ($other (quote $other)))))

; Project follows the order of the cuts. Open follows the fair order
; of the entire calculation, including the cost of each score.
(= (live:project (Basis $name $body $law) $grant $ticket $mode $module $input)
   (let* (($work (work:live
             (let $p (module:search $module (quote (cuts $input)))
                (let $row (live:rows $p)
                  (live:score $module $mode $body $row)))))
          ($_ (work:schedule $work dfs)))
      (live:attach (Basis $name $body $law) $grant $ticket $mode $work)))

; Check access before inspecting the source. The cursor itself checks
; its own grant again on dispatch, even if its owner moved.
(= (live:visit $guard $work $q)
   (case $q
     ((Cancel (work:cancel $work))
      ((Take $limit $fuel)
        (if (and (numerals:integer? $limit) (numerals:integer? $fuel))
          (case (work:view $work)
            (((Frontier $_sent $_ready $_waiting $_order $_steps)
               (case (live:current $guard)
                 ((Checked (take $work $limit $fuel))
                  ($why (Withheld $why (work:cancel $work))))))
             ($denied $denied)))
          (Residual expected-natural)))
      ($_ (Residual unknown-request)))))

(= (live:ask (Ready $ctl) $q) (App $ctl $q))
(= (live:mode (Started $how $_pull)) $how)
(= (live:take (Started $_how $pull) $q) (App $pull $q))
