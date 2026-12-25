!(import-as! &self revision rev)
!(import! &self relay (answers))
!(import-as! &self evidence ev)

; Each invitation authorizes *requesting* one packet. The sender
; keeps the dispatch record private and gives out only the request
; grant. Even a retained preview must not contain the packet.
(= (share:invite $tag $packet)
   (if (rev:closed (quote ($tag $packet)))
     (let* (($owner (world:recorded (quote ((Open)))))
            ($grant (world:grant $owner (quote (Rule (take (Open)) (Requested)))))
            ($release (world:grant $owner (quote (Rule (take (Requested)) (Sent)))))
            ($stop (world:grant $owner (quote (Rule (take (Requested)) (Cancelled))))))
       (Dispatch $tag $owner $grant $release $stop $packet))
     InvalidInvitation))

(= (share:request (Dispatch $tag $world $ask $send $stop $packet)) $ask)
(= (share:advance $right)
   (case (propose $right)
      ((no-match no-match) (revoked revoked)
       ($p (commit $right $p)))))
(= (share:withdraw (Dispatch $tag $world $ask $send $stop $packet))
   (let* (($a (world:revoke $world $ask))
          ($b (world:revoke $world $send)))
      (case (share:advance $stop)
        ((no-match (case (world:facts $world)
            ((((Sent)) AlreadyReleased) ($prior Cancelled))))
         ($result $result)))))

(= (share:send (Dispatch $tag $world $ask $send $stop $packet))
   (case (share:advance $send)
     (((Committed ((Sent))) (Publication $tag $packet))
      ($why (Withheld $tag $why)))))

; A packet can be a list of observations. This is a union of
; attributed reports, not a union of votes for each possible value.
; The route is a generation chosen by the sender, not a content hash.
(= (share:entry $x) (case $x (((Observation $id $value) True) ($bad False))))
(= (share:valid $rows)
    (if (and (rev:closed $rows) (== (get-metatype $rows) Expression))
        (foldl-atom $rows True $ok $item (and $ok (share:entry $item)))
        False))

(= (share:import $publication)
   (case $publication
     (((Publication $route $rows)
        (if (and (rev:closed $route) (share:valid $rows))
          (Archive (sort-atom
             (foldl-atom $rows () $all (Observation $id $value)
                (ev:insert $all (Through $route $id $value)))))
          InvalidPacket))
      ($other InvalidPacket))))

(= (share:merge (Archive $a) (Archive $b)) (Archive (ev:union $a $b)))
(= (share:active (Archive $rows) $live)
   (filter-atom $rows (Through $route $id $v) (ev:has $live $route)))

(= (share:for $book $live $key)
   (filter-atom (share:active $book $live) (Through $route $id $v) (== $id $key)))

(= (share:lookup $book $live $key)
   (if (and (rev:closed (quote ($key $live))) (== (get-metatype $live) Expression))
      (let* (($rows (share:for $book $live $key))
             ($vals (sort-atom (foldl-atom $rows () $set (Through $r $i $v)
                                        (ev:insert $set $v)))))
         (case $vals
           ((() Unknown)
            (($only) (Supported $only $rows))
            ($many (Conflict $many $rows)))))
      InvalidQuery))

(= (share:selected $source $keys)
   (let (Observation $i $v) (match $source (Live $id $value) (Observation $id $value))
      (if (ev:has $keys $i) (Observation $i $v) (fail))))
(= (share:select $source $keys)
   (if (and (rev:closed $keys) (== (get-metatype $keys) Expression))
       (sort-atom (answers (quote (share:selected $source $keys))))
       InvalidSelection))
