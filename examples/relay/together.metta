; The engineer and the witness must agree on the channel and on
; the continuation, even though its bound name is different.
!(bind! &hall (world:recorded (quote
    ((Send west 42) (Send east 42)
     (Receive west (fn x (Delivered west x)))
     (Receive east (fn x (Delivered east x)))
     (Inspect east (fn z (Delivered east z))) (Clear east)))))

!(bind! &engineer (world:grant &hall (quote
    (Participant (Team dispatch send witness) send
       (Ports (channel $ch) (continuation $k))
       (Rule (, (take (Send $ch $v)) (take (Receive $ch (fn x (ctx $k x))))
                (absent (Stop $ch)))
             (ctx $k $v))))))
!(bind! &permission (quote
    (Participant (Team dispatch send witness) witness
       (Ports (channel $route) (continuation $report))
       (Rule (, (take (Inspect $route (fn u (ctx $report u)))) (read (Clear $route)))
             (Witnessed $route)))))
!(bind! &witness (world:grant &hall &permission))
!(propose &engineer)
!(bind! &both (Together &engineer &witness))
!(bind! &first (propose &both))
!(preview &first)
!(world:facts &hall)

; A new grant for the same declaration cannot spend the old ticket.
!(world:revoke &hall &witness)
!(commit &both &first)
!(bind! &again (world:grant &hall &permission))
!(bind! &next (Together &engineer &again))
!(commit &next &first)
!(bind! &ticket (propose &next))
!(commit &next &ticket)
!(commit &next &ticket)
!(world:facts &hall)
!(world:history &hall)
