!(import! &self effects (AskFor Program))

; Keep the owner and continuation on the receiving side. A delegate
; receives only the right to publish one particular checked reply.
(= (port:open $schema $label $client)
   (case (scope:generalize $label)
     (((Contextual 0 $tag) (port:register $schema $tag $client))
      ($open InvalidLabel))))

(= (port:register $schema $label $client)
   (case (module:query $schema (quote (type:normal $client)))
     (((Answers ((Normal (Program $Q $R $A) (AskFor $Q $R $A $q $resume))))
         (Port (world:recorded (quote ((Waiting $label)))) $schema $label
               (quote (AskFor $Q $R $A $q $resume))))
      ((Answers ((Rejected $why $code))) (BadClient $why))
      ($other (NotWaiting $other)))))

(= (port:fibre $Q $R $q) (quote (App (Ann (Pi i $Q (Sort 0)) $R) $q)))

(= (port:grant $port $sender $reply)
   (case (scope:generalize $sender)
     (((Contextual 0 $tag) (port:authorize $port $tag $reply))
      ($open InvalidSender))))

(= (port:authorize (Port $world $schema $label (AskFor $Q $R $A $q $k)) $sender $reply)
   (let $ty (port:fibre $Q $R $q)
     (case (module:query $schema (quote (type:check $reply $ty)))
       (((Answers ((Checked $T)))
           (world:grant $world
             (quote (Rule (take (Waiting $label))
                          (Delivered $label $sender $q $reply)))))
        ((Answers ((Rejected $why $term))) (BadReply $why))
        ($other (WaitingForEvidence $other))))))

(= (port:revoke (Port $world $schema $label $request) $grant)
   (world:revoke $world $grant))

(= (port:history (Port $world $schema $label $request))
   (world:history $world))

; Delivery consumes Waiting. The receiving continuation is checked in
; the same module. It produces another program; it runs no other handler.
(= (port:continue $schema $Q $R $A $q $k $reply)
   (let* (($ty (port:fibre $Q $R $q))
          ($next (quote (App (Ann (Pi r $ty (Program $Q $R $A)) $k) $reply))))
     (module:query $schema (quote (type:normal $next)))))

(= (port:read (Port $world $schema $label (AskFor $Q $R $A $q $k)))
   (case (world:facts $world)
     ((((Waiting $label)) (Pending $label))
      (((Delivered $label $sender $q $reply))
         (case (port:continue $schema $Q $R $A $q $k $reply)
            (((Answers ((Normal (Program $Q $R $A) $program)))
                (Resumed $label $sender $q $reply $program))
             ($unknown (Unresolved $unknown)))))
      (((Received $label $sender)) (Closed $label $sender))
      ($other (Unexpected $other)))))

; Reading the next program is repeatable. Handing off the unique
; delivery also replaces the message with a terminal receipt.
(= (port:receive $port)
   (case (port:read $port)
     (((Resumed $label $sender $q $reply $program)
         (let* (((Port $owner $schema $label $client) $port)
                ($ack (world:grant $owner (quote
                      (Rule (take (Delivered $label $sender $q $reply))
                            (Received $label $sender)))))
                ($sent (commit $ack (propose $ack))))
           (case $sent
              (((Committed $changed) (Resumed $label $sender $q $reply $program))
               ($why (NotReceived $why))))))
      ($other $other))))

; Sample the epoch before looking, so an edit between a miss and
; sleeping cannot be lost. A grant can lapse while the facts stand.
(= (port:proposal $world $rule)
   (let $before (work:source-epoch $world)
     (case (world:propose $world $rule)
       ((no-match
          (case (work:after-change $world $before $rule)
            ((Work:Changed (port:proposal $world $rule))
             ($why $why))))
        ($offer $offer)))))

; A Transform offers all its successors. Commit only a single one.
(= (port:await $world $rule)
   (case (port:proposal $world $rule)
     (((Offers $one) (commit $rule $one))
      ($other $other))))
