; Reuse the exact development and its two resumable searches.
; Installation and the initial examples finish before the timers start.
!(include "../../examples/relay/observations/rotation.metta")
!(remove-atom &self (= (rotate $l $r) (join-lists $l $l)))
!(add-atom &self (= (rotate $l $r) (join-lists $r $l)))
!(import! &self system)

(= (trial $label $claim $fuel)
   (let* (($start (system:monotonic-ns))
          ($job (auto &self &book $claim))
          ((Page ((Proved (Definition $T $p))) $state) (take $job 1 $fuel))
          ($found (system:monotonic-ns))
          ($check (car-atom (type:check $p $T)))
          ($checked (system:monotonic-ns))
          ($rest (if (== $state complete) complete (take $job 3 $fuel)))
          ($finished (system:monotonic-ns)))
     (ElapsedNs $label (FirstChecked (- $found $start)) (Replay (- $checked $found) $check)
                (Remainder (- $finished $checked) $rest))))

!(trial Append &length-law 2000000)
!(trial Rotation &claim 3000000)
