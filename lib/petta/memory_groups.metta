; Atomically replace one caller-named group of Memory rows in a durable space.
; A group head holds its revision, caller metadata and the IDs it owns. The rows
; keep their usual representation and can be queried with other collection rows.
!(import! &self (library lib_memory_collection))
!(import! &self (library space_transaction))
!(import! &self (library store))
!(import! &self (library json))

(= (memory:group-header $group $heads)
   (case $heads
     ((() (GroupVersion 0 Missing ()))
      (((MemoryGroupV1 $group $generation $metadata $ids)) (GroupVersion $generation $metadata $ids))
      ($other (SpaceRefused invalid-group-head)))))

; Read before capturing the source bytes. Preparing chunks needs no open lease.
(= (memory:group-read $socket $handle $group)
   (if (not (is-ground $group)) (SpaceRefused nonground-group)
     (let $pattern (MemoryGroupV1 $group $generation $meta $ids)
     (case (space:observe $socket $handle ((scope head $pattern $pattern)) () 2 30000)
       (((SpaceObserved (space $uuid $sid $_ $_ $_ $_ $_) $_ $_ ((SpaceRead head $heads)))
         (case (memory:group-header $group $heads)
           (((GroupVersion $gen $metadata $members) (GroupBase $uuid $sid $group $gen $metadata $members))
            ($bad $bad))))
        ($failure $failure))))))

(= (memory:row-scope $id)
   (let $pattern (Memory $id $r $p $v $doc $meta) (scope $id $pattern $pattern)))

; The operation key is durable. Hash the complete command wire value (including
; raw tensor bytes), so changing the input under the same key is a conflict.
(= (memory:group-replace $socket $handle $base $key $profile $dimensions $domain $metadata $rows)
   (case ($handle $base)
     ((((space $uuid $sid $_ $_ $_ $_ $_) (GroupBase $uuid $sid $group $generation $prior $owned))
       (if (not (and (and (is-ground ($base $profile $dimensions $domain $metadata $rows)) (== (get-type $key) String))
                     (and (== (get-metatype $rows) Expression) (or (== $domain finite) (== $domain cosine)))))
         (SpaceRefused invalid-group-command)
         (case (store:encode ($base $profile $dimensions $domain $metadata $rows))
         (((StoreEncoded $bytes)
           (memory:group-prepare $socket $handle $base $key (str:sha256 $bytes)
             $profile $dimensions $domain $metadata $rows))
          ($failure $failure)))))
      ($other (SpaceRefused group-store-mismatch)))))

(= (memory:group-prepare $socket $handle (GroupBase $u $s $group $generation $prior $owned)
       $key $digest $profile $dimensions $domain $metadata $rows)
   (let* (($checks (map-atom $rows $row (memory:validate-vector $profile $dimensions $domain $row)))
          ($bad (filter-atom $checks $result (!= $result Valid)))
          ($ids (map-atom $rows $row (let (Memory $id $_ $_ $_ $_ $_) $row $id))))
     (if (!= $bad ()) (car-atom $bad)
       (if (!= (size-atom (unique-atom $ids)) (size-atom $rows)) (SpaceRefused invalid-group-ids)
         (let* (($header (MemoryGroupV1 $group $g $m $i))
                ($contract (MemoryProfile $p $description))
                ($points (map-atom (unique-atom (union-atom $owned $ids)) $id (memory:row-scope $id)))
                ($reads (list:append ((scope header $header $header) (scope profile $contract $contract)) $points))
                ($writes (cons-atom $header (map-atom $points $scope (let (scope $_ $pat $_) $scope $pat))))
                ($started (space:begin $socket $handle $key $digest $reads $writes 2 30000)))
           (case $started
             (((SpaceTransaction (SpaceObserved $_ $_ $_ $results) $_ $_)
               (memory:group-commit $socket $started $group (GroupVersion $generation $prior $owned)
                 $profile $dimensions $metadata $rows $ids (cdr-atom $results)))
              ($replay-or-error $replay-or-error))))))))

(= (memory:group-old-ops $owned $points)
   (if (== $points ()) ()
     (let* (((SpaceRead $id $old) (car-atom $points)) ($rest (cdr-atom $points)))
       (case $old
         ((() (memory:group-old-ops $owned $rest))
          (($one)
           (if (memory:member $id $owned)
             (case (memory:group-old-ops $owned $rest)
               (((SpaceRefused $why) (SpaceRefused $why)) ($ops (cons-atom (remove $one) $ops))))
             (SpaceRefused (occupied-id $id))))
          ($duplicates (SpaceRefused (duplicate-id $id))))))))

(= (memory:group-commit $socket $tx $group (GroupVersion $gen $before $owned)
       $profile $dim $metadata $rows $ids $results)
   (let* (((SpaceRead header $heads) (car-atom $results))
          (($contract $points) (decons-atom (cdr-atom $results))))
     (if (!= (memory:group-header $group $heads) (GroupVersion $gen $before $owned))
       (SpaceRefused stale-group-version)
       (case $contract
         (((SpaceRead profile ((MemoryProfile $profile $desc)))
           (if (== $dim (memory:profile-dimension $desc))
             (case (memory:group-old-ops $owned $points)
               (((SpaceRefused $why) (SpaceRefused $why))
                ($removed
                 (let* (($next (+ $gen 1))
                        ($head (MemoryGroupV1 $group $next $metadata $ids))
                        ($drop (map-atom $heads $old (remove $old)))
                        ($put (map-atom $rows $row (add $row)))
                        ($ops (list:append $drop (list:append $removed (cons-atom (add $head) $put)))))
                   (space:publish $socket $tx (space:request-id) (GroupVersion $next $metadata $ids) $ops)))))
             (SpaceRefused group-dimension-mismatch)))
          ($other (SpaceRefused group-profile-mismatch)))))))

(= (memory:one-result $stage $results)
   (case $results ((($one) $one) ($other (SpaceRefused (callback-cardinality $stage (size-atom $other)))))))

; Read exactly once after observing the group. The caller supplies both the
; content identity (which can include preparation configuration) and the
; preparation function. A refused preparation publishes nothing.
(= (memory:group-refresh $socket $handle $group $key $profile $dim $domain $read $identity $prepare)
   (case (memory:group-read $socket $handle $group)
     (((GroupBase $u $s $group $gen $old $ids)
       (let $base (GroupBase $u $s $group $gen $old $ids)
         (case (memory:one-result read (collapse (eval ($read $group))))
           (((GroupInput $bytes)
             (case (memory:one-result identity (collapse (eval ($identity $bytes))))
               (((SpaceRefused $why) (SpaceRefused $why))
                ((Error $origin $detail) (Error $origin $detail))
                ($stamp (case $old
                 (((GroupMetadata $stamp $_) (GroupUnchanged $gen))
                  ($different
                   (case (memory:one-result prepare (collapse (eval ($prepare $group $bytes))))
                     (((GroupPrepared $meta $rows)
                       (memory:group-replace $socket $handle $base $key $profile $dim $domain
                         (GroupMetadata $stamp $meta) $rows))
                      ($failure $failure))))))))))
            ($failure $failure)))))
      ($failure $failure))))

(= (memory:profile-dimension $description)
   (let $dim (json:get (json:parse $description) "embedding_output_dim")
     (if (if (memory:integer? $dim) (> $dim 0) False) $dim
       (SpaceRefused invalid-profile-dimensions))))

; Install the embedding description once on an empty space. The native caller
; supplies its profile identity and serialized description, just as on reopen.
(= (memory:ensure-profile $socket $handle $profile $description)
   (let* (($pat (MemoryProfile $p $d))
          ($dim (memory:profile-dimension $description)))
     (if (== $dim (SpaceRefused invalid-profile-dimensions)) $dim
       (case (space:observe $socket $handle ((scope profile $pat $pat)) ($pat) 2 30000)
         (((SpaceObserved $h $rs $ws ((SpaceRead profile $found)))
           (case $found
             ((() (let (space $_ $_ $_ $_ $_ $_ $count) $h
                    (if (== $count 0)
                      (case (space:commit $socket (SpaceObserved $h $rs $ws ((SpaceRead profile ())))
                              (space:request-id) ((add (MemoryProfile $profile $description))))
                        (((reply $_ ok $_) (MemoryProfile $profile $description)) ($failure $failure)))
                      (SpaceRefused nonempty-unprofiled-collection))))
              (((MemoryProfile $profile $description)) (MemoryProfile $profile $description))
              ($other (SpaceRefused profile-mismatch)))))
          ($failure $failure))))))

; A single replaceable cache owns a revision-bound projection. The service
; remains authoritative: observe its profile and revision on every request.
; Build on a frozen cursor in pages. Warm queries transfer only their hits.
!(bind! &memory-durable-recall (new-state Missing))

(= (memory:recall-space $socket $handle $query $k $filter $selector $limit $lease)
   (let* (((space $uuid $sid $_ $_ $_ $_ $_) $handle) ($key ($socket $uuid $sid))
          ($found (case (get-state &memory-durable-recall)
            (((Tracked $key $boot $token $index)
              (__cetta_lib_store_recall live $index $socket $handle $boot $token $limit $lease $query $k $filter $selector))
             ($_ Reopen)))))
     (case $found
       ((Reopen (memory:finish-selector $selector $query $k
                   (memory:open-recall $socket $key $handle $query $k $filter $selector $limit $lease)))
        ((RecallOrderRequired $rev $readBoot $idx)
         (let $selection (memory:ordered-result $socket $handle $readBoot $idx $rev $limit $lease $query $k $filter $selector)
           (memory:finish-selector $selector $query $k
             (case $selection
               ((Reopen (memory:open-recall $socket $key $handle $query $k $filter $selector $limit $lease))
                ($success $success))))))
        ((RecallRows $rows) (eval ($selector $query $k $rows)))
        ($answer $answer)))))

(= (memory:ordered-result $socket $handle $boot $index $rev $limit $lease $query $k $filter $selector)
   (case (memory:read-in-owner-order $socket $handle $boot $index $rev $limit $lease $query $k $filter $selector)
     (((MemoryFailure query stale-projection) Reopen) ($observed $observed))))

(= (memory:read-in-owner-order $socket $handle $boot $index $rev $limit $lease $query $k $filter $selector)
   (let* (((space $uuid $sid $name $backend $kind $_ $count) $handle)
          ($h (space $uuid $sid $name $backend $kind $rev $count))
          ($pat (Memory $id $r $profile $vector $doc $meta))
          ($reply (space:query-order $socket $h $pat $boot $rev $limit $lease)))
     (case $reply
       (((reply $_ ok slot-order)
         (memory:select-result (OwnerOrder $index $rev slot-order) $query $k $filter $selector))
        ((reply $_ ok (slot-permutation $positions))
         (memory:select-result (OwnerOrder $index $rev $positions) $query $k $filter $selector))
        ((reply $_ ok $snapshot)
         (case $snapshot
           (((snapshot $boot $_ $sid $rev $_ $_)
             (case (space-tx:read-snapshot $socket $h $snapshot)
               (((SpaceRows $positions)
                 (memory:select-result (OwnerOrder $index $rev $positions) $query $k $filter $selector))
                ($failure $failure))))
            ($_ (let $_ (space:close $socket $snapshot) (SpaceRefused stale-observation))))))
        ((reply $_ error stale-order) Reopen)
        ((reply $_ error $_)
         (let $rid (space:request-id)
           (case (space:call $socket (request $rid hello) 5000)
             (((reply $_ ok (service $_ $_ $_ $_ $caps))
               (if (memory:member query-order (cdr-atom $caps)) $reply
                 (case (memory:build-recall-view $socket $boot $h $limit $lease False)
                   (((RecallView $_ $old) (memory:select-result $old $query $k $filter $selector))
                    ($failure $failure)))))
              ($failure $failure)))))
        ($failure $failure)))))

(= (memory:open-recall $socket $key $handle $query $k $filter $selector $limit $lease)
   (if (not (memory:valid-filter? $filter)) (MemoryFailure query invalid-filter)
     (let $view (case (space:project-since $socket $handle $limit $lease none Memory MemoryProfile)
         (((reply $_ ok (projection $boot $token $h rebuild))
           (case (memory:build-recall-view $socket $boot $h $limit $lease True)
             (((RecallView $count (Versioned $idx $rev))
               (let $_ (change-state! &memory-durable-recall (Tracked $key $boot $token $idx))
                 (TrackedView $idx $boot $token $h)))
              ($error $error))))
          ((reply $_ error $_) (memory:prior-protocol-view $socket $handle $limit $lease))
          ($error $error)))
       (case $view
         (((TrackedView $idx $boot $token $h)
           (let $read (case (__cetta_lib_store_recall live $idx $socket $h $boot $token $limit $lease $query $k $filter $selector)
                  (((RecallOrderRequired $rev $currentBoot $currentIndex)
                    (memory:ordered-result $socket $h $currentBoot $currentIndex $rev $limit $lease $query $k $filter $selector))
                   ($ready $ready)))
             (case $read ((Reopen (SpaceRefused stale-observation)) ($answer $answer)))))
          ((RecallView $_ $index) (memory:select-result $index $query $k $filter $selector))
          ($error $error))))))

(= (memory:prior-protocol-view $socket $handle $limit $lease)
   (case (space:read-version $socket $handle $limit $lease)
     (((reply $_ ok (read-version $boot $h)) (memory:recall-snapshot $socket $boot $h $limit $lease))
      ((reply $id error $reason)
       (memory:legacy-recall-view $socket $handle $limit $lease (reply $id error $reason)))
      ($error $error))))

; Earlier protocol versions may reject an unknown read as a revision
; mismatch. Negotiate on refusal before using their authorized snapshot path.
(= (memory:legacy-recall-view $socket $handle $limit $lease $refusal)
   (let $rid (space:request-id)
     (case (space:call $socket (request $rid hello) 5000)
       (((reply $_ ok (service $_ $_ $_ $_ $caps))
         (if (memory:member read-version (cdr-atom $caps)) $refusal
           (case (space:describe $socket $handle)
             (((reply $_ ok $h) (memory:build-recall-view $socket AnyBoot $h $limit $lease False))
              ($error $error)))))
        ($error $error)))))

(= (memory:recall-snapshot $socket $boot $h $limit $lease)
   (let $key ($socket $boot $h)
     (case (get-state &memory-durable-recall)
       (((RecallCache $key $count $index)
         (if (> $count $limit) (reply (space:request-id) error query-row-limit) (RecallView $count $index)))
        ($other (case (memory:build-recall-view $socket $boot $h $limit $lease False)
          (((RecallView $count $index)
            (let $_ (change-state! &memory-durable-recall (RecallCache $key $count $index))
              (RecallView $count $index)))
           ($error $error))))))))

(= (memory:build-recall-view $socket $boot $h $limit $lease $positioned)
   (let $head (MemoryProfile $p $desc)
     (case (space:query $socket $h $head $head $limit $lease)
       (((reply $_ ok $snapshot)
         (case $snapshot
           (((snapshot $actual $_ $_ $_ $_ $_)
             (if (and (!= $boot AnyBoot) (!= $actual $boot))
               (let $_ (space:close $socket $snapshot) (SpaceRefused stale-observation))
               (case (space-tx:read-snapshot $socket $h $snapshot)
                 (((SpaceRows ((MemoryProfile $profile $description)))
                   (case (memory:profile-dimension $description)
                     (((SpaceRefused $why) (SpaceRefused $why))
                      ($dim (memory:recall-rows $socket $actual $h $profile $dim $limit $lease $positioned)))))
                  ((SpaceRows $_) (SpaceRefused invalid-collection-profile))
                  ($error $error))))))))
        ($failure $failure)))))

(= (memory:recall-rows $socket $boot $h $profile $dim $limit $lease $positioned)
   (let $row (Memory $id $r $p $v $doc $meta)
     (case (if $positioned (space:query-positions $socket $h $row $row $limit $lease)
                           (space:query $socket $h $row $row $limit $lease))
       (((reply $_ ok $snapshot)
         (let* (($result (memory:build-snapshot-index $socket $boot $h $profile $dim $positioned $snapshot))
                ($_ (space:close $socket $snapshot))) $result))
        ($failure $failure)))))

(= (memory:build-snapshot-index $socket $expected $h $profile $dim $positioned (snapshot $boot $cursor $source $rev $n $lease))
   (if (or (!= $boot $expected) (!= $rev (space-tx:revision $h))) (SpaceRefused stale-observation)
     (case (if $positioned (let (space $_ $_ $_ $backend $_ $_ $span) $h
                            (__cetta_lib_store_recall layout $profile $dim $n $span $rev $backend))
                           (__cetta_lib_store_recall new $profile $dim $n))
       (((MemoryFailure $id $reason) (MemoryFailure $id $reason))
        ($index (case (memory:build-recall-page $socket (snapshot $boot $cursor $source $rev $n $lease)
                        $index 0 128 $n)
                  (((RecallView $count $idx) (RecallView $count (if $positioned (Versioned $idx $rev) $idx)))
                   ($error $error))))))))

(= (memory:build-recall-page $socket $snapshot $index $offset $page $total)
   (case (space:fetch $socket $snapshot $offset $page)
     (((reply $_ ok (page $_ $offset $rows $next $done))
       (case (__cetta_lib_store_recall append $index (cdr-atom $rows))
         (((MemoryFailure $id $why) (MemoryFailure $id $why))
          ($used (if $done
            (if (== $used $total) (RecallView $total $index) (SpaceRefused incomplete-recall-view))
            (memory:build-recall-page $socket $snapshot $index $next $page $total))))))
      ((reply $rid error page-byte-limit)
       (if (> $page 1) (memory:build-recall-page $socket $snapshot $index $offset
         (/ (- $page (% $page 2)) 2) $total) (reply $rid error page-byte-limit)))
      ($failure $failure))))
