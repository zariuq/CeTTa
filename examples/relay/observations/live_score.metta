; Retain the checked law, both programs and one grant. Work observes
; the original steps. Results permits the change of measurement.
!(include "square_law.metta")
!(bind! &answer (square:proof))

!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &pass))

!(bind! &ready (live:prepare &measure &goal &answer &pass &ticket))

!(live:ask &ready Current)
; These are snapshots for ordinary unmetered execution in either host.
!(live:ask &ready (Emit Work 3))

; A separate owner agrees to publish the selected program only while
; its live equation satisfies the proved law. Preview keeps the slot.
!(bind! &queue (world:recorded (quote ((Pending)))))
!(bind! &claim
    (let* (((Page ((Proved (Definition $_t $p))) $_) &answer)
           ((Request $f $rhs) (plan:request &goal)))
       (plan:claim $f $rhs $p)))
!(bind! &release
    (let (Plan ThroughSum $text) (live:ask &ready (Emit Results 3))
       (Requires &claim (quote (Rule (take (Pending)) (Publish $text))))))
!(bind! &send (world:grant &queue &release))
!(bind! &offer (propose &send))
!(let ((Publish $text)) (preview &offer) (Plan ThroughSum $text))

; The isolated cursor retains its suffix across an unrelated edit.
!(bind! &trial (live:ask &ready (Open Results 2)))
!(live:mode &trial)
!(live:take &trial (Take 1 1))
!(add-atom &self (= (irrelevant $x) $x))
!(live:ask &ready Current)
!(live:take &trial (Take 1 5000000))
!(live:take &trial (Take 3 5000000))
!(lean:live)

; A relevant edit invalidates the paused suffix. A fresh request
; can still read the new equation and calculate its answers.
!(bind! &pending (live:ask &ready (Open Results 2)))
!(live:take &pending (Take 1 5000000))
!(remove-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r))))
!(add-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (plus (times $l $r) (times $l $r)))) (times $r $r))))
!(review &answer)
!(commit &send &offer)
!(world:facts &queue)

!(live:ask &ready Current)
!(live:take &pending (Take 3 5000000))
!(live:ask &ready (Emit Results 3))
!(let $job (live:ask &ready (Open Results 2))
    (Revision (live:mode $job) (live:take $job (Take 4 5000000))))
!(lean:live)

; Restoring the equation permits a new run. The lost suffix stays
; cancelled. Revoking the grant then stops a separate paused run.
!(add-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (times $l $r))) (times $r $r))))
!(remove-atom &self (= (quadratic $l $r)
    (plus (plus (times $l $l) (plus (times $l $r) (plus (times $l $r) (times $l $r)))) (times $r $r))))

!(live:ask &ready Current)
!(live:take &pending (Take 3 5000000))
!(commit &send &offer)
!(bind! &fresh (world:grant &queue &release))
!(bind! &retry (propose &fresh))
!(let (Committed ((Publish $text))) (commit &fresh &retry) (Plan ThroughSum $text))
!(commit &fresh &retry)
!(bind! &lock (live:ask &ready (Open Results 2)))
!(live:take &lock (Take 1 1))
!(world:revoke &hall &pass)
!(live:take &lock (Take 1 5000000))
!(live:ask &ready (Emit Results 3))
!(live:take &lock Cancel)
!(live:prepare &measure &goal &answer &pass &ticket)
!(lean:live)
