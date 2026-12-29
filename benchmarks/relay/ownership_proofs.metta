; Benchmark checking the elaborated proofs of separate-commute and
; run-right-sound from examples/relay/observations/owned_memory.metta.
;
; Usage:
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta 3
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta separate-commute 5
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta converse separate-commute
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta control named accepted
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta control named both
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta replay named 4
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta emit named
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta emit
;   ./cetta --quiet --lang relay benchmarks/relay/ownership_proofs.metta emit separate-commute
;
; Each theorem's declared (Definition $T $t) is elaborated once via
; (type:elaborate (Ann $T $t)). Checking the resulting full proof at its
; elaborated goal type is timed separately from reading and elaboration,
; alongside a close altered-proof neighbour (transposing bound m1 and m2
; in the elaborated proof body) that must be rejected with type-mismatch.
; The emit option prints a JSON array of [theorem, [label, bytes, ask, expected], ...]
; rows whose Ask requests replay in the signature preceding each theorem.
; replay compares full, body, named and written forms. Only named and
; full are exported. The altered written proof can still need a domain.
!(import! &self develop (by-symmetry))
!(import! &self image)
!(import! &self json)
!(import! &self system)
!(import! &self str)
!(include "../../examples/relay/observations/owned_memory.metta")

(= (declared $name)
   (match &self (: $name (Definition $T $t)) (Definition $T $t)))

(= (verdict-short $res)
   (case $res
     (((Checked $T) Checked)
      ((Rejected $why $where) (Rejected $why))
      ($other (Unexpected (car-atom $other))))))

(= (ask-text $q)
   (let $doc (quote (Source (Ask $q)))
     (case (source:write sexpr $doc)
       (((Unreadable $why) (source:write sexpr (image:named $doc)))
        ($text $text)))))

; Depth-tracked transposition of the two innermost outer-bound variables
; (Bound d <-> Bound (d + 1)), corresponding to memory parameters m1 and m2
; inside both run-right-sound and separate-commute.
(= (swap-pair-at $d $site)
   (case (scope:view $site)
     (((Bound $i)
       (if (== $i $d) (scope:make $site (Bound (+ $d 1)))
         (if (== $i (+ $d 1)) (scope:make $site (Bound $d)) $site)))
      ((Body $body)
       (let $next (swap-pair-at (+ $d 1) $body)
         (scope:make $site (Body $next))))
      ((Children $xs)
       (let $ys (map-atom $xs $x (swap-pair-at $d $x))
         (scope:make $site (Children $ys))))
      ($other $site))))

(= (swap-in-proof-body $site)
   (case (scope:view $site)
     (((Body $body)
       (let $next (swap-in-proof-body $body)
         (scope:make $site (Body $next))))
      ((Children ($op $arg))
       (if (== (scope:view $op) (Leaf Lam))
         (let $next (swap-in-proof-body $arg)
           (scope:make $site (Children (quote ($op $next)))))
         (swap-pair-at 0 $site)))
      ($other (swap-pair-at 0 $site)))))

(= (alter-proof-body $body)
   (let (Contextual 0 $out) (swap-in-proof-body (Contextual 0 $body)) $out))

(= (repeat-check $full $goal $n)
   (if (== $n 0) Checked
     (case (type:check $full $goal)
       (((Checked $T) (repeat-check $full $goal (- $n 1)))
        ($bad (Stopped $n (verdict-short $bad)))))))

(= (prepare-theorem $name)
   (case (declared $name)
     (((Definition $T $t)
       (let* (($t0 (system:monotonic-ns))
              ($elab (type:elaborate (Ann $T $t)))
              ($t1 (system:monotonic-ns)))
         (case $elab
           (((Elaborated $goal $full)
             (case $full
               (((Ann $annT $body)
                 (let $bad-body (alter-proof-body $body)
                   (if (== $bad-body $body)
                     (UnchangedNeighbour $name)
                     (Prepared $name (- $t1 $t0) $goal $full
                               (quote (Ann $annT $bad-body))))))
                ($other (UnexpectedProofShape $name (car-atom $other))))))
            ($bad (ElaborateFailed $name (verdict-short $bad)))))))
      ($missing (MissingDeclaration $name)))))

(= (measure-one $name $n)
   (case (prepare-theorem $name)
     (((Prepared $thm $elab-ns $goal $full $bad-full)
       (let* (($c0 (system:monotonic-ns))
              ($changed (verdict-short (type:check $bad-full $goal)))
              ($c1 (system:monotonic-ns)))
         (case $changed
           (((Rejected type-mismatch)
             (let* (($g0 (system:monotonic-ns))
                    ($verdict (repeat-check $full $goal $n))
                    ($g1 (system:monotonic-ns)))
               (OwnershipProof $thm
                 (Elaborate (ElapsedNs $elab-ns))
                 (Check (Repeats $n) (ElapsedNs (- $g1 $g0)) $verdict)
                 (Changed (ElapsedNs (- $c1 $c0)) $changed))))
            ($unexpected (UnexpectedChanged $thm $unexpected))))))
      ($err $err))))

; Ask for the same law in the other direction. Check the original proof
; at that different goal, then check the library's symmetry proposal.
(= (wrong-goal $name)
   (let* (((Definition $T $t) (declared $name))
          ((Elaborated $goal $proof) (type:elaborate (Ann $T $t)))
          ((Proposed $opposite $repair) (by-symmetry &self $name))
          ((Normal (Sort $level) $other) (type:normal $opposite)))
     (if (== $other $goal) (UnchangedGoal $name)
        (let* (($start (system:monotonic-ns))
               ($res (verdict-short (type:check $proof $other)))
               ($end (system:monotonic-ns))
               ($fixed (verdict-short (type:check $repair $other))))
           (Converse $name $res (ElapsedNs (- $end $start)) (Symmetry $fixed))))))

; Opening one declaration gives its checked body and the explicit
; arguments of its calls. The receiving theory supplies their definitions.
(= (submission named $name)
   (let (Elaborated $_ (Ann $T $t)) (type:elaborate (Ref $name)) (quote (Submission $T $t))))
(= (submission written $name)
   (let (Definition $T $t) (declared $name) (quote (Submission $T $t))))
(= (submission full $name)
   (let* (((Definition $T $t) (declared $name))
          ((Elaborated $goal $full) (type:elaborate (Ann $T $t))))
     (quote (Submission $goal $full))))
(= (submission body $name)
   (let (Submission $_ (Ann $T $t)) (submission full $name)
     (quote (Submission $T $t))))

(= (sample $form $name $controls)
   (let* (((Typed $goal) (type:infer (Ref $name)))
          ((Submission $T $t) (submission $form $name))
          ($mutated (case $t
            (((Ann $A $body) (let $bad (alter-proof-body $body) (quote (Ann $A $bad))))
             ($other (alter-proof-body $other)))))
          ((Checked $answer) (type:check $t $T))
          (($tag $why $where)
            (if (== $controls both) (type:check $mutated $T) (Skipped change ()))))
     (if (and (== $answer $goal) (not (== $t $mutated)))
       (quote (Ready $T $t $mutated $tag $why))
       (Inconsistent $name))))

(= (control $form $controls)
   (if (or (== $controls accepted) (== $controls both))
     (map-atom (quote (run-right-sound separate-commute)) $name
       (case (sample $form $name $controls)
         (((Ready $T $t $bad $tag $why) (Control $name Checked (Changed $tag $why)))
          ($other (Inconsistent $name)))))
     (Usage control form (one-of accepted both))))

(= (emit-row $form $name)
   (case (sample $form $name both)
     (((Ready $T $t $mutated Rejected type-mismatch)
       (let* (($good (ask-text (quote (car-atom (type:check $t $T)))))
              ($bad (ask-text (quote (car-atom (type:check $mutated $T)))))
              ($label (str:concat $name "")))
         (JsonArray
           ($label
            (JsonArray ("check" (str:byte-length $good) $good "Checked"))
            (JsonArray ("changed" (str:byte-length $bad) $bad "Rejected"))))))
      ($err (EmitVerifyFailed $name)))))

(= (timed-input $form $name)
   (let* (((Ready $T $t $_ $tag $why) (sample $form $name both))
          ($bytes (str:byte-length (ask-text (quote (car-atom (type:check $t $T)))))))
     (Ready (quote (Check $t $T))
            (Sample $name (Bytes $bytes) (SameGoal True) (Changed $tag $why)))))

; Alternate theorems so the previous checked declaration cannot
; satisfy a repeated request for the same body.
(= (replay-pair (Check $a $A) (Check $b $B) $n)
   (if (== $n 0) Checked
     (case (type:check $a $A)
       (((Checked $x)
         (case (type:check $b $B)
           (((Checked $y) (replay-pair (Check $a $A) (Check $b $B) (- $n 1)))
            ($bad (Stopped second $n (car-atom $bad))))))
        ($bad (Stopped first $n (car-atom $bad)))))))

(= (compare-pair $form $n)
   (case (let* (((Ready $a $x) (timed-input $form run-right-sound))
                ((Ready $b $y) (timed-input $form separate-commute))
                ($t0 (system:monotonic-ns))
                ($result (replay-pair $a $b $n))
                ($t1 (system:monotonic-ns)))
           (Replay $form $x $y (Pairs $n $result) (ElapsedNs (- $t1 $t0))))
     ((Empty (NoPair $form)) ($out $out))))

(= (positive-count $arg)
   (let $digits (str:concat $arg "")
     (if (and (> (str:char-length $digits) 0) (str:is-all-in digit $digits))
       (let $n (str:string->number $digits)
         (if (> $n 0) (Count $n) ExpectedPositiveCount))
       ExpectedPositiveCount)))

(= (select-target $arg)
   (let $s (str:concat $arg "")
     (if (== $s "separate-commute") (Targets (separate-commute))
       (if (== $s "run-right-sound") (Targets (run-right-sound))
         UnknownTheorem))))

(= (run-targets $targets $n)
   (map-atom $targets $thm (measure-one $thm $n)))

(= (emit-targets $form $targets)
   (json:stringify (JsonArray (map-atom $targets $thm (emit-row $form $thm)))))

!(case (system:args)
   ((() (run-targets (quote (separate-commute run-right-sound)) 1))
    ((emit) (emit-targets full (quote (separate-commute run-right-sound))))
    ((emit named) (emit-targets named (quote (separate-commute run-right-sound))))
    ((control $form $controls) (control $form $controls))
    ((replay $form $count)
     (case (positive-count $count)
       (((Count $n) (compare-pair $form $n))
        ($err $err))))
    ((converse $which)
     (case (select-target $which)
       (((Targets ($name)) (wrong-goal $name))
        ($err $err))))
    ((emit $which)
     (case (select-target $which)
       (((Targets $ts) (emit-targets full $ts))
        ($err $err))))
    (($arg)
     (case (select-target $arg)
       (((Targets $ts) (run-targets $ts 1))
        (UnknownTheorem
         (case (positive-count $arg)
           (((Count $n) (run-targets (quote (separate-commute run-right-sound)) $n))
            ($err $err)))))))
    (($which $count)
     (case (select-target $which)
       (((Targets $ts)
         (case (positive-count $count)
           (((Count $n) (run-targets $ts $n))
            ($err $err))))
        ($err $err))))
    ($other (Usage (optional theorem) (optional count) (or emit (optional theorem))
                   (or converse theorem) (or replay form count) (or control form controls)))))
