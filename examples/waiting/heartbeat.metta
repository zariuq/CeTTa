; A server that is alive leaves an atom at &net and renews it from time to time.
;
; There are two questions about that.  (read (alive $s)) asks for the signs of life, and
; a renewed one is another atom, so each is heard.  Whether there is one is what
; (once (read (alive $s))) and (absent (alive $s)) ask.  A renewal in one step is no news
; for them.  They tell that the server has come up and that it has gone down.
;
; Proved for every course of events in MeTTapedia: InteractionLaws/HoldingAnew/Transactions.
!(import! &self waiting)
!(bind! &net (new-space))
!(bind! &heard (new-space))

!(whenever (transform &net (read (alive $s)) (add-atom &heard (beat $s))))
!(whenever (transform &net (, (read (server $s)) (once (read (alive $s)))) (add-atom &heard (up $s))))
!(whenever (transform &net (, (read (server $s)) (absent (alive $s))) (add-atom &heard (down $s))))

(= (times $what)
   (let $all (collapse (match &heard $what $what)) (size-atom $all)))
(= (report $when $s)
   (let* (($beats (times (beat $s))) ($ups (times (up $s))) ($downs (times (down $s))))
     (println! ($when $s beats $beats up $ups down $downs))))

; A server comes and is alive, both in one step.
!(whenever (transform &net (take (comes $s)) (, (server $s) (alive $s)) &net))
!(add-atom &net (comes a))
!(report comes a)

; It renews its atom in one step.
!(transform &net (take (alive a)) (alive a) &net)
!(report renewed-in-one-step a)

; The new one first, and then one is taken: at no moment there is none.  An await fires once,
; and a transform would take both.
!(add-atom &net (alive a))
!(await (transform &net (take (alive a)) (the-old-one a) &heard))
!(report the-new-one-first a)

; A transaction is one step for all others, whatever it does inside.
!(transaction (let $old (transform &net (take (alive a)) taken) (add-atom &net (alive a))))
!(report renewed-in-a-transaction a)

; Another server.  The question is asked for each, so this one is greeted, too.
!(add-atom &net (comes b))
!(report comes b)
!(report the-other a)

; The first one stops.
!(transform &net (take (alive a)) (gone a) &heard)
!(report stops a)

; It starts again and renews its atom in two steps, the old one first.  In between there is
; none, and that is an alarm.
!(add-atom &net (alive a))
!(report starts-again a)
!(transform &net (take (alive a)) (gone a) &heard)
!(add-atom &net (alive a))
!(report the-old-one-first a)
!(report the-other b)
