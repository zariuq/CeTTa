; Specialize a finite request program to the currently listed
; replies. A retained choice is justified for this inventory only.
!(import! &self frontier)
!(import! &self relay (reverse))
!(import! &self lists (cons nil))
!(import-as! &self occurs hop)
!(import-as! &self mathematics math)
!(import! &self effects (AskFor Program))
!(import! &self port)
!(import! &self session)
!(import! &self session (look spend))
!(import! &self outcome)
!(import! &self trail)
!(import-as! &self evidence ev)

(= (live:inventory $tag $facts)
   (let $items (foldl-atom $facts () $acc $e
       (case $e
         (((Reply $id $key $v)
            (if (== $id $tag) (cons-atom (quote (Input $key $v)) $acc) $acc))
          ($other $acc))))
      (sort-atom $items)))

; A successful inspection preserves all copies. A spend removes
; exactly one copy before the continuation is evaluated.
(= (live:later $op $item $stock)
   (case $op
     ((look (if (ev:has $stock $item) (quote (Stock $stock)) Missing))
      (spend
        (let (Scan $gone $rest)
           (foldl-atom $stock (Scan False ()) (Scan $used $xs) $x
              (if (and (not $used) (== $x $item)) (Scan True $xs)
                  (Scan $used (cons-atom $x $xs))))
           (if $gone (Stock (reverse $rest)) Missing)))
      ($bad (Unresolved access)))))

; Equal replies are not required. What matters for this observer
; is the residual computation and the bag available to it.
(= (live:offer $m $session $stock $client $all $i $v $progress)
   (let* (((Scan $seen $kept) $progress)
          ((AskFor $Q $R $A $q $k) $client)
          (($mode $K $key) $q) ($item (quote (Input $key $v))))
      (case (live:later $mode $item $stock)
        ((Missing $progress)
         ((Stock $remaining)
            (case (port:continue $m $Q $R $A $q $k $v)
              (((Answers ((Normal (Program $t $f $a) $next)))
                 (let $task (quote (Task $next $remaining))
                    (if (ev:has $seen $task) $progress
                      (let* (((cons $T $head $tail) $all)
                             ($proof (hop:path $T $v $all $i))
                             ($frame (quote (Used $q $v $proof)))
                             ($child (live:walk $m $session $remaining $next))
                             ($merge (frontier:join $kept $frame $child)))
                        (Scan (cons-atom $task $seen) $merge)))))
               ($bad (Unresolved continuation)))))
         ($other $other)))))

(= (live:menu $m $session $stock $p $all $rest $i $progress)
   (case ($rest $progress)
     ((((nil $T) (Scan $seen $kept)) $kept)
      (((cons $T $v $tail) (Scan $seen $kept))
         (let $result (live:offer $m $session $stock $p $all $i $v $progress)
            (live:menu $m $session $stock $p $all $tail (+ 1 $i) $result)))
      (($tail (Scan $seen $kept)) (Unresolved menu))
      ($bad $progress))))
(= (live:walk $m $session $stock $p)
   (case $p
     (((AskFor $Q $R $A $q $k)
        (case (trail:menu $m $session $q)
          (((Menu $type $xs)
             (live:menu $m $session $stock $p $xs $xs 0 (Scan () (Frontier ()))))
           ($bad $bad))))
      ($other (frontier:node (fn child (live:walk $m $session $stock child)) $m $session $p)))))

(= (live:plan-in $schema $session $stock)
   (if (== (module:inspect $schema) (math:document ()))
     (case (trail:start $schema $session)
       (((TrailCursor $m (Session $K $R $A $P $menu $client $proof) $root ())
         (case (live:walk $m $session $stock $root)
           (((Frontier $xs) (frontier:review $session $xs))
            ($bad $bad))))
        ((TrailCursor $m $other $p $past) (Outside menu))
        ($bad $bad)))
     ChangedDeclarations))

; An empty specialization is relative to the available replies.
; It is not a proof of absence over other stocks.
(= (live:compile-in $schema $tag $session $facts)
   (if (and (ev:closed (quote (For $tag $session $facts))) (== (get-metatype $facts) Expression))
      (let* (($stock (live:inventory $tag $facts))
             ($plan (live:plan-in $schema $session $stock))
             ($result (outcome:project (session:emit $tag $plan))))
         (case $result
           (((Requires $premise $t) (quote (AtStock $stock $result)))
            (NoListedPath (quote (AtStock $stock NoLivePath)))
            ($bad $bad))))
      (Outside inputs)))
(= (live:compile $tag $session $facts)
   (live:compile-in (math:freeze) $tag $session $facts))

; Only the owner inspects the full inventory. Ask again for the
; complete current set of offers after any edit. Old permissions
; still apply to their literal rules until revoked or invalidated.
(= (live:propose $owner $tag $session)
   (let $before (world:facts $owner)
      (case (live:compile $tag $session $before)
        (((AtStock $stock NoLivePath)
           (if (== $before (world:facts $owner)) NoLivePath ChangedInventory))
         ((AtStock $stock (Requires $premise $t))
           (let* (($g (world:grant $owner (quote (Requires $premise $t))))
                  ($offers (propose $g)))
              (if (== $before (world:facts $owner))
                 (quote (Current $g $offers))
                 (let $_ (world:revoke $owner $g) ChangedInventory))))
         ($bad $bad)))))
