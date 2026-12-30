; With --relay-text measure examples/relay/observations/Measure.ndjson.
; The proof search runs at load time. Use checked_score.metta for that cost.
; Each read opens a fresh cursor over the same installed code, visits once
; for the first answer and once for the suffix.
!(include "../../examples/relay/observations/square_law.metta")
!(bind! &answer (square:proof))
!(import! &self system)
!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &pass))

(= (guard-steps $plan)
   (let* (($job (work:live (live:ask $plan Current)))
          ($result (take $job 2))
          ((Frontier $_1 $_2 $_3 $_4 $steps) (work:view $job))
          ($_ (work:cancel $job)))
        (Check $result $steps)))

(= (run-score $offer $op $what $size)
   (let* (($start (system:monotonic-ns))
          ($job (live:ask $offer (quote ($op $what $size))))
          ($opened (system:monotonic-ns))
          ($head (live:take $job (Take 1 30000000)))
          ($first (system:monotonic-ns))
          ($suffix (live:take $job (Take (+ $size 1) 30000000)))
          ($end (system:monotonic-ns)))
     (ElapsedNs (live:mode $job) ($op (- $opened $start))
         (First (- $first $opened) $head) (Rest (- $end $first) $suffix))))

; Complete requests include selection, evaluation, sorting and both
; grant checks. Keep the first use of each private catalog visible.
(= (whole-score $offer $what $size)
   (let* (($start (system:monotonic-ns))
          ($bag (live:ask $offer (Query $what $size)))
          ($end (system:monotonic-ns)))
      (QueryNs $what $size (- $end $start) $bag)))

!(bind! &prepared
   (let* (($start (system:monotonic-ns))
          ($offer (live:prepare &measure &goal &answer &pass &ticket))
          ($end (system:monotonic-ns)))
      (Installed (- $end $start) $offer)))
!(let (Installed $t $_offer) &prepared (PrepareNs $t))
!(bind! &use (let (Installed $_t $offer) &prepared $offer))
!(guard-steps &use)
!(run-score &use Open Work 2)
!(run-score &use Open Results 2)
!(run-score &use Open Results 2)
; Compare each projected suffix with CETTA_MAM_CHARGED_REFERENCE=1.
!(run-score &use Project Work 2)
!(run-score &use Project Results 2)
!(run-score &use Project Results 2)

!(whole-score &use Work 3)
!(whole-score &use Results 3)
!(whole-score &use Work 3)
!(whole-score &use Results 3)
!(whole-score &use Work 4)
!(whole-score &use Results 4)
!(guard-steps &use)

; Reusing recorded reads is cheaper than reconstructing the judgment.
; A new equation requires inspection even when the proof survives.
!(add-atom &self (weather hot))
!(guard-steps &use)
!(guard-steps &use)
!(add-atom &self (= (irrelevant $x) $x))
!(guard-steps &use)
!(lean:live)
