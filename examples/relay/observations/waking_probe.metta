; A receiver installed before its answer. The first worker is revoked
; and a second one receives the same sample from the same world.
; The channel is a quoted process. Renaming a to b preserves it.
; Replacing the bound reply by the constant absent changes it.
!(include "standing_probe.metta")
!(import! &self port)

(= (waking-lesson $value)
   (let* (($x (probe-input (choose-probe &obs
                 (consistent-candidates &obs &typed-checked) &probe-pool)))
          ($channel (quote (@ (Get (@ (Probe $x)) (a. (Report a))))))
          ($same (quote (@ (Get (@ (Probe $x)) (b. (Report b))))))
          ($other (quote (@ (Get (@ (Probe $x)) (b. (Report absent))))))
          ((successor $handler) (listen $channel $x))
          ($box (world:recorded (quote ((permit $channel) $handler))))
          ($step (world:grant $box (quote (Transform ((step one)) (observe record)))))
          ($noise (world:grant $box (quote
                    (Rule (read (permit $channel)) (sample $other $x $value)))))
          ($send (world:grant $box (quote
                   (Rule (read (permit $channel)) (sample $same $x $value)))))
          ($lab (world:recorded (quote ((Permit reader)))))
          ($grant (world:grant $lab (quote (Rule (read (Permit reader)) (,)))))
          ($ticket (propose $grant))
          ($a (work:live (port:await $box $step)))
          ($b (work:live (port:await $box $step)))
          ($watch (work:watch $a $grant $ticket))
          ($first (take $a 1))
          ($second (take $b 1))
          ($_noise (commit $noise (propose $noise)))
          ($still (take $b 1))
          ($before (prediction))
          ($_sent (commit $send (propose $send)))
          ($off (world:revoke $lab $grant))
          ($blocked (take $a 1))
          ($_cancel (work:cancel $a))
          ((Page ((Committed (Observed (record $target $x $y)))) complete) (take $b 1))
          ($again (take $b 1))
          ($facts (world:facts $box))
          ($left (quote ((permit $channel) (record $channel $x $y) (sample $other $x $value))))
          ($exact (and (== $target $channel) (== $facts $left)))
          ($new (if $exact (ev:assert &obs live (Obs $x $y)) Unconfirmed))
          ($after (prediction))
          ($withdrawn (ev:withdraw &obs live))
          ($last (prediction)))
     (Awake $x (Armed $watch $first $second) (Other $still $before)
        (Revoked $off $blocked) (Received $y $again) (Stored $exact)
        (Learned $new $after) (Withdrew $withdrawn $last))))

!(waking-lesson (5))
