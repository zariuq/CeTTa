; Joint scientific discovery, evidence-aware PLN revision, and held-out
; learning in a single Relay run.
;
; Two authored executable regulator worlds (sticky vs drift) agree on every
; single-step action and differ only through duplicate transition occurrences
; after reaching the warm state. A synthesized two-step experiment runs once
; against a linear instrument, feeds the project's exact rational WM-PLN
; evidence calculus with overlapping reports and duplicate derivations, and
; selects which world's training prefix is fitted into an isolated learned
; module. Withdrawing one calibration link flips the live conclusion and the
; learned model; evaluation labels stay strictly outside training throughout.

!(import! &self science (explain investigate revise synthesize))
!(import-as! &self evidence ev)
!(import-as! &self probability dm)
!(import-as! &self revision rev)
!(import! &self learn)
!(import! &self skill)
!(import! &self image)
!(import! &self relay (reverse))

; ---------------------------------------------------------------------------
; 1. Authored executable competing worlds (calibrated ticket width k = 4)
; ---------------------------------------------------------------------------
; Every (Edge model state action observation next) row is one uniform ticket.
; Repeated rows are deliberate: they encode non-uniform rational weights.

; World sticky: from start or calm, probe emits 0 with 3/4 tickets and 1 with
; 1/4; once warm, probe sticks at 1 with 3/4 tickets. pulse is fair (2/4, 2/4).
(Edge sticky start probe 0 calm)
(Edge sticky start probe 0 calm)
(Edge sticky start probe 0 calm)
(Edge sticky start probe 1 warm)
(Edge sticky start pulse 0 calm)
(Edge sticky start pulse 0 calm)
(Edge sticky start pulse 1 warm)
(Edge sticky start pulse 1 warm)

(Edge sticky calm probe 0 calm)
(Edge sticky calm probe 0 calm)
(Edge sticky calm probe 0 calm)
(Edge sticky calm probe 1 warm)
(Edge sticky calm pulse 0 calm)
(Edge sticky calm pulse 0 calm)
(Edge sticky calm pulse 1 warm)
(Edge sticky calm pulse 1 warm)

(Edge sticky warm probe 0 calm)
(Edge sticky warm probe 1 warm)
(Edge sticky warm probe 1 warm)
(Edge sticky warm probe 1 warm)
(Edge sticky warm pulse 0 calm)
(Edge sticky warm pulse 0 calm)
(Edge sticky warm pulse 1 warm)
(Edge sticky warm pulse 1 warm)

; World drift: identical to sticky from start and calm, and identical on every
; single-step word, but memoryless from warm (probe still emits 0 with 3/4).
(Edge drift start probe 0 calm)
(Edge drift start probe 0 calm)
(Edge drift start probe 0 calm)
(Edge drift start probe 1 warm)
(Edge drift start pulse 0 calm)
(Edge drift start pulse 0 calm)
(Edge drift start pulse 1 warm)
(Edge drift start pulse 1 warm)

(Edge drift calm probe 0 calm)
(Edge drift calm probe 0 calm)
(Edge drift calm probe 0 calm)
(Edge drift calm probe 1 warm)
(Edge drift calm pulse 0 calm)
(Edge drift calm pulse 0 calm)
(Edge drift calm pulse 1 warm)
(Edge drift calm pulse 1 warm)

(Edge drift warm probe 0 calm)
(Edge drift warm probe 0 calm)
(Edge drift warm probe 0 calm)
(Edge drift warm probe 1 warm)
(Edge drift warm pulse 0 calm)
(Edge drift warm pulse 0 calm)
(Edge drift warm pulse 1 warm)
(Edge drift warm pulse 1 warm)

; Duplicate-collapsed models (width 2): collapsing repeated Edge rows into
; sets erases the separation between sticky and drift completely.
(Edge dedup_sticky start probe 0 calm)
(Edge dedup_sticky start probe 1 warm)
(Edge dedup_sticky start pulse 0 calm)
(Edge dedup_sticky start pulse 1 warm)
(Edge dedup_sticky calm probe 0 calm)
(Edge dedup_sticky calm probe 1 warm)
(Edge dedup_sticky calm pulse 0 calm)
(Edge dedup_sticky calm pulse 1 warm)
(Edge dedup_sticky warm probe 0 calm)
(Edge dedup_sticky warm probe 1 warm)
(Edge dedup_sticky warm pulse 0 calm)
(Edge dedup_sticky warm pulse 1 warm)

(Edge dedup_drift start probe 0 calm)
(Edge dedup_drift start probe 1 warm)
(Edge dedup_drift start pulse 0 calm)
(Edge dedup_drift start pulse 1 warm)
(Edge dedup_drift calm probe 0 calm)
(Edge dedup_drift calm probe 1 warm)
(Edge dedup_drift calm pulse 0 calm)
(Edge dedup_drift calm pulse 1 warm)
(Edge dedup_drift warm probe 0 calm)
(Edge dedup_drift warm probe 1 warm)
(Edge dedup_drift warm pulse 0 calm)
(Edge dedup_drift warm pulse 1 warm)

; Uncalibrated world: missing one probe ticket at start (width 3 != 4).
(Edge uncal start probe 0 calm)
(Edge uncal start probe 0 calm)
(Edge uncal start probe 1 warm)
(Edge uncal calm probe 0 calm)
(Edge uncal calm probe 0 calm)
(Edge uncal calm probe 0 calm)
(Edge uncal calm probe 1 warm)
(Edge uncal warm probe 0 calm)
(Edge uncal warm probe 1 warm)
(Edge uncal warm probe 1 warm)
(Edge uncal warm probe 1 warm)

; ---------------------------------------------------------------------------
; 2. Project WM-PLN evidence bridge, selection policy, and train/holdout split
; ---------------------------------------------------------------------------
; Exact WM-PLN evidence counts (n+, n-) with total w = n+ + n- > 0 map to
; calibrated SimpleTruthValue (STV s c) at prior scale k > 0 via:
;   s = n+ / w,   c = w / (w + k).
; Inversion in revision recovers w = k * c / (1 - c) and n+ = s * w.
(= (evidence->stv $pos $total $scale)
   (if (and (dm:exact $pos) (and (dm:exact $total) (dm:exact $scale)))
       (if (and (> $total 0) (and (> $scale 0) (and (>= $pos 0) (<= $pos $total))))
           (STV (/ $pos $total) (/ $total (+ $total $scale)))
           InvalidEvidence)
       InvalidEvidence))

; This observer assigns four units to a calibrated experiment. Multiplying
; every ticket count changes the denominator but leaves this weight alone.
!(bind! &trial-weight 4)
(= (record-experiment $space $id $evidence $report)
   (case (quote ($evidence $report))
     ((((Evidence $word $data (Posterior $topic $pos $total)) (Report $name $topic $proof $stv))
       (ev:assert $space $id (ExperimentRun $word $data)))
      ($other 0))))

(= (first-estimate $revision)
   (case $revision
     (((Alternatives $topic $weight ($est)) $est)
      ($other NoUniqueEstimate))))

(= (naive->claim $names $basis $naive)
   (case $naive
     (((NaiveEstimate $w $stv) (Estimate $names $basis $stv))
      ($other $other))))

; Naive pairwise WM-PLN hplus across all reports, ignoring overlapping support
; bases (double-counts shared observations through bridge).
(= (naive-step $scale $acc $entry)
   (case $acc
     (((Counts $ap $aw)
       (case $entry
         (((Report $nm $tp $pf (STV $s $c))
           (if (and (dm:prob $s) (dm:prob $c))
               (if (and (> $c 0) (< $c 1))
                   (let $w (/ (* $scale $c) (- 1 $c))
                     (Counts (+ $ap (* $s $w)) (+ $aw $w)))
                   OutsideChart)
               InvalidReport))
          ($bad InvalidReport))))
      ($err $err))))

(= (naive-hplus $scale $reports)
   (if (dm:exact $scale)
       (if (> $scale 0)
           (if (== (get-metatype $reports) Expression)
               (case (foldl-atom $reports (Counts 0 0) $acc $entry (naive-step $scale $acc $entry))
                 (((Counts $p $w)
                   (if (> $w 0)
                       (NaiveEstimate $w (STV (/ $p $w) (/ $w (+ $w $scale))))
                       NoEvidence))
                  ($err $err)))
               InvalidReport)
           InvalidScale)
       InvalidScale))

; Multi-path justification with two identical duplicate calibrated derivations
; alongside the overlapping bridge derivation.
(= (audit-proof)
   (Either (Both (Via cal (Given exp)) (Given aux))
           (Either (Both (Via cal (Given exp)) (Given aux))
                   (Both (Given exp) (Given aux)))))

; Decision policy from a live revision outcome for topic sticky. Equal-weight
; ties and neutral 1/2 strength stay Ambiguous rather than picking one world.
(= (select-world $revision)
   (case $revision
     (((Alternatives sticky $weight ($est))
       (case $est
         (((Estimate $names $basis (STV $s $c))
           (if (dm:prob $s)
               (if (> $s 1/2) (Selected sticky (STV $s $c) $weight $names $basis)
                   (if (< $s 1/2) (Selected drift (STV $s $c) $weight $names $basis)
                       (Ambiguous Neutral (STV $s $c))))
               (InvalidSelection $est)))
          ($bad (InvalidSelection $bad)))))
      ((Alternatives sticky $weight ()) (InvalidSelection EmptyAlternatives))
      ((Alternatives sticky $weight $many)
       (if (== (get-metatype $many) Expression)
           (Ambiguous Tie $weight $many)
           (InvalidSelection $revision)))
      ((NoEvidence sticky) (Undecided sticky))
      ($other (InvalidSelection $other)))))

; Strict train / held-out split per world regime (indices 0..5 train, 6..9
; held-out). Held-out labels are never passed to skill:fit, learn:discover,
; or skill:admit.
;   sticky : order-2 stateful recurrence  y[n+2] = 1 + y[n] + y[n+1]
;   drift  : order-1 memoryless recurrence y[n+1] = -1 + 2 * y[n]
;   damped : order-1 rational recurrence   y[n+1] = 4 + (1/2) * y[n]
(= (train-prefix sticky) (quote (2 3 6 10 17 28)))
(= (train-prefix drift)  (quote (2 3 5 9 17 33)))
(= (train-prefix damped) (quote (32 20 14 11 19/2 35/4)))

(= (heldout-labels sticky) (quote (46 75 122 198)))
(= (heldout-labels drift)  (quote (65 129 257 513)))
(= (heldout-labels damped) (quote (67/8 131/16 259/32 515/64)))
(= (heldout-labels NoWorld) ())

(= (other-world $w)
   (case $w
     ((sticky drift)
      (drift sticky)
      ($other NoWorld))))

; Fit and admit an isolated module strictly from the selected training prefix.
(= (train-selected $selection $max-order)
   (case $selection
     (((Selected $world $stv $w $names $basis)
       (let* (($prefix (train-prefix $world))
              ($idea (skill:fit $prefix $max-order))
              ($hyp (skill:admit $idea)))
         (Trained $world $hyp)))
      ($open (NoModel $open)))))

(= (trained-world (Trained $w $h)) $w)
(= (trained-world (NoModel $why)) NoWorld)
(= (trained-hyp (Trained $w $h)) $h)
(= (trained-hyp (NoModel $why)) (NoHypothesis $why))

(= (hyp-evidence $hyp)
   (case $hyp
     (((Hypothesis $pre $rule $mod) (skill:evidence $hyp))
      ($other $other))))

(= (hyp-forecast $hyp $n)
   (case $hyp
     (((Hypothesis $pre $rule $mod) (learn:forecast $rule $pre $n))
      ($other $other))))

(= (hyp-query $hyp $idx)
   (case $hyp
     (((Hypothesis $pre $rule $mod) (skill:query $hyp $idx))
      ($other $other))))

(= (hyp-image-at $hyp $idx)
   (case $hyp
     (((Hypothesis $pre $rule $mod)
       (module:query (image:load (skill:image $hyp)) (quote (sequence $idx))))
      ($other $other))))

(= (hyp-prepare $hyp)
   (case $hyp
     (((Hypothesis $pre $rule $mod) (skill:prepare $hyp))
      ($other $other))))

(= (proc-apply $proc $idx)
   (case $proc
     (((Procedure $local $f) (skill:apply $proc $idx))
      ($other $other))))

(= (proc-stats $proc)
   (case $proc
     (((Procedure $local $f) (skill:stats $proc))
      ($other $other))))

; Evaluate a frozen admitted hypothesis across held-out labels without
; refitting: skill:revise checks each next index against the original module.
(= (eval-holdout-step $hyp $labels $preds $ok)
   (if (== $labels ())
       (HeldOutMatched $ok (reverse $preds))
       (let ($y $rest) (decons-atom $labels)
         (case (skill:revise $hyp $y)
           (((Continues $next)
             (eval-holdout-step $next $rest (cons-atom $y $preds) (+ $ok 1)))
            ($counter $counter))))))

(= (eval-holdout $hyp $labels)
   (case $hyp
     (((Hypothesis $pre $rule $mod)
       (if (and (== (get-metatype $labels) Expression) (not (== $labels ())))
           (eval-holdout-step $hyp $labels () 0)
           NoHoldoutLabels))
      ($bad InvalidHypothesis))))

(= (apply-indices $proc $indices)
   (case $proc
     (((Procedure $local $f) (map-atom $indices $i (skill:apply $proc $i)))
      ($other $other))))

; ---------------------------------------------------------------------------
; 3. Stage 1 — Experiment synthesis and linear instrument execution
; ---------------------------------------------------------------------------
!(Step1A (explain 4 sticky drift (quote (probe))))
!(Step1B (explain 4 sticky drift (quote (pulse))))
!(Step1C (synthesize 4 sticky drift (quote (probe pulse)) 1))
!(Step1D (synthesize 4 sticky drift (quote (probe pulse)) 2))
!(Step1E (explain 4 sticky drift (quote (probe probe))))

; Linear instrument: each Next ticket can be consumed at most once.
!(bind! &trial (world:new (quote ((State s0) (Next s0 probe 1 s1) (Next s1 probe 1 s2)))))
!(bind! &exp-result (investigate &trial 4 sticky drift (quote (probe pulse)) 2))
!(Step1F &exp-result)
!(Step1G (world:facts &trial))
!(Step1H (investigate &trial 4 sticky drift (quote (probe pulse)) 2))
!(Step1I (revise 4 sticky drift (quote (probe probe)) (quote (1 0)))
         (rev:from-posterior alt_exp (Via cal (Given exp)) 4 &trial-weight
           (revise 4 sticky drift (quote (probe probe)) (quote (1 0)))))

; ---------------------------------------------------------------------------
; 4. Stage 2 — Evidence-aware PLN revision, overlap, duplicates, and ledger
; ---------------------------------------------------------------------------
!(bind! &lab-report (rev:from-posterior lab_exp (Via cal (Given exp)) 4 &trial-weight &exp-result))
!(bind! &aux-report (Report aux_sensor sticky (Given aux) (evidence->stv 4 4 4)))
!(bind! &bridge-report (Report bridge sticky (Both (Given exp) (Given aux)) (evidence->stv 1 5 4)))
!(bind! &reports (&lab-report &aux-report &bridge-report))
!(bind! &pass (rev:compile sticky 4 &reports))

!(bind! &ledger (new-space))
!(Step2A (ev:assert &ledger cal calibrated)
         (record-experiment &ledger exp &exp-result &lab-report)
         (ev:assert &ledger aux (BenchReading high))
         (ev:assert &ledger cal duplicate))

; Duplicate derivation occurrences vs minimal support vs joint-world mass.
!(Step2B (ev:minimal (audit-proof))
         (ev:holds (audit-proof) (ev:live &ledger))
         (ev:count (audit-proof) (ev:live &ledger))
         (ev:explain &ledger (audit-proof))
         (ev:mass (audit-proof)
           (quote ((Weight 1 ())
                   (Weight 1 (aux))
                   (Weight 1 (cal exp))
                   (Weight 1 (aux exp))
                   (Weight 1 (aux cal exp))))))

; Live overlap-aware revision vs order-reversed compilation vs naive hplus.
!(bind! &rev-before (rev:at &pass (ev:live &ledger)))
!(bind! &est-before (first-estimate &rev-before))
!(bind! &naive-before (naive-hplus 4 &reports))
!(bind! &est-naive (naive->claim (bridge lab_exp aux_sensor) (aux cal exp) &naive-before))
!(Step2C &rev-before
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-before)
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-naive)
         (rev:at (rev:compile sticky 4 (reverse &reports)) (ev:live &ledger))
         &naive-before)

; ---------------------------------------------------------------------------
; 5. Stage 3 — Train from live conclusion (prefix only) and test held-out
; ---------------------------------------------------------------------------
!(bind! &sel-before (select-world &rev-before))
!(bind! &trained-before (train-selected &sel-before 3))
!(bind! &world-before (trained-world &trained-before))
!(bind! &hyp-before (trained-hyp &trained-before))
!(bind! &proc-before (hyp-prepare &hyp-before))

!(Step3A &sel-before (hyp-evidence &hyp-before))
!(Step3B (eval-holdout &hyp-before (heldout-labels &world-before))
         (hyp-forecast &hyp-before 4)
         (apply-indices &proc-before (quote (6 7 8 9)))
         (proc-stats &proc-before))

; Cross-check against the rival world's held-out stream, verify stored training
; evidence stayed untouched by held-out evaluation, portable image load, and
; lexical isolation from a caller-defined equation named sequence.
(= (sequence $n) (LocalScope $n))
!(Step3C (eval-holdout &hyp-before (heldout-labels (other-world &world-before)))
         (hyp-evidence &hyp-before)
         (hyp-image-at &hyp-before 9)
         (sequence 6)
         (hyp-query &hyp-before 6)
         (proc-apply &proc-before 6))

; ---------------------------------------------------------------------------
; 6. Stage 4 — Live withdrawal flips conclusion and re-selects learned model
; ---------------------------------------------------------------------------
!(Step4A (ev:withdraw &ledger cal)
         (ev:assert &ledger cal recalibrated)
         (ev:live &ledger)
         (ev:count (audit-proof) (ev:live &ledger))
         (ev:explain &ledger (audit-proof)))

!(bind! &rev-after (rev:at &pass (ev:live &ledger)))
!(bind! &est-after (first-estimate &rev-after))
!(Step4B &rev-after
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-before)
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-after))

!(bind! &sel-after (select-world &rev-after))
!(bind! &trained-after (train-selected &sel-after 3))
!(bind! &world-after (trained-world &trained-after))
!(bind! &hyp-after (trained-hyp &trained-after))
!(bind! &proc-after (hyp-prepare &hyp-after))

!(Step4C &sel-after
         (hyp-evidence &hyp-after)
         (eval-holdout &hyp-after (heldout-labels &world-after))
         (apply-indices &proc-after (quote (6 7 8 9)))
         (proc-stats &proc-after)
         (eval-holdout &hyp-after (heldout-labels (other-world &world-after))))

; Further withdrawals: removing exp causes a non-monotonic reversal back to
; sticky (aux_sensor alone, lower confidence 1/2); removing aux leaves
; NoEvidence, rev:confirm reports NoEvidence, and learner refuses to fabricate.
!(bind! &wd-exp (ev:withdraw &ledger exp))
!(bind! &rev-aux (rev:at &pass (ev:live &ledger)))
!(bind! &est-aux (first-estimate &rev-aux))
!(Step4D &wd-exp
         (ev:count (audit-proof) (ev:live &ledger))
         &rev-aux
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-before)
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-after)
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-aux)
         (select-world &rev-aux))

!(bind! &wd-aux (ev:withdraw &ledger aux))
!(bind! &rev-empty (rev:at &pass (ev:live &ledger)))
!(Step4E &wd-aux
         &rev-empty
         (rev:confirm sticky 4 &reports (ev:live &ledger) &est-aux)
         (select-world &rev-empty)
         (train-selected (select-world &rev-empty) 3))

; ---------------------------------------------------------------------------
; 7. Stage 5 — Exact rational regime and negative / boundary controls
; ---------------------------------------------------------------------------
!(bind! &hyp-damped (skill:admit (skill:fit (train-prefix damped) 3)))
!(bind! &proc-damped (hyp-prepare &hyp-damped))
!(Step5A (hyp-evidence &hyp-damped)
         (eval-holdout &hyp-damped (heldout-labels damped))
         (apply-indices &proc-damped (quote (6 7 8 9)))
         (proc-stats &proc-damped))

; Science boundary controls: duplicate-collapsed worlds, uncalibrated model,
; and an anomalous observation from both revision and the instrument.
!(bind! &bad-trial (world:new (quote ((State s0) (Next s0 probe 1 s1) (Next s1 probe 2 s2)))))
!(Step5B (explain 2 dedup_sticky dedup_drift (quote (probe probe)))
         (synthesize 2 dedup_sticky dedup_drift (quote (probe pulse)) 2)
         (explain 4 sticky uncal (quote (probe probe)))
         (revise 4 sticky uncal (quote (probe probe)) (quote (1 1)))
         (revise 4 sticky drift (quote (probe probe)) (quote (1 2)))
         (rev:from-posterior bad (Given exp) 4 &trial-weight
           (investigate &bad-trial 4 sticky drift (quote (probe pulse)) 2)))

; Evidence and revision boundary controls: ambiguous Either report, boundary
; confidence values, reused report name, open proof, neutral 1/2, and tie.
!(bind! &tie-rev (rev:at (rev:compile sticky 4
    ((Report high sticky (Given a) (STV 1 1/2))
     (Report low sticky (Given a) (STV 0 1/2)))) (a)))
!(bind! &neutral-rev (rev:at (rev:compile sticky 4
    ((Report even sticky (Given a) (STV 1/2 1/2)))) (a)))
!(Step5C (rev:compile sticky 4 (quote ((Report dup sticky (Either (Given a) (Given b)) (STV 1/2 1/2)))))
         (rev:compile sticky 4 (quote ((Report full sticky (Given a) (STV 1 1)))))
         (rev:compile sticky 4 (quote ((Report zero sticky (Given a) (STV 1 0)))))
         (rev:compile sticky 4 (quote ((Report same sticky (Given a) (STV 1 1/2))
                                       (Report same sticky (Given b) (STV 1 1/2)))))
         (ev:count (Both (Given a) (Unfinished b)) (quote (a)))
         (select-world &neutral-rev)
         &tie-rev
         (select-world &tie-rev)
         (train-selected (select-world &tie-rev) 3))

; Learning boundary controls: forged certificate, rank-deficient prefix with
; diverging valid continuations, and unresolvable noisy sequence.
(= (ambig-sample) (quote (0 0 0 0 1 1 1 1)))
(= (ambig-rule $slope) (Recurrence (quote (0 0 0 0)) (1 $slope 0 0 0)))
!(Step5D (skill:admit (Candidate (train-prefix sticky) (Recurrence (quote (2)) (quote (-1 2)))))
         (learn:fit (ambig-sample) 4)
         (learn:check (ambig-rule 0) (ambig-sample))
         (learn:check (ambig-rule 1) (ambig-sample))
         (learn:forecast (ambig-rule 0) (ambig-sample) 1)
         (learn:forecast (ambig-rule 1) (ambig-sample) 1)
         (skill:fit (quote (1 3 2 4 3 6 2 4 1 4 7 11)) 3)
         (skill:admit (skill:fit (quote (1 3 2 4 3 6 2 4 1 4 7 11)) 3)))
