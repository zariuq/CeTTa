; Measure implicit-argument proof certification and reconstruction for
; `forget` and `advance` from examples/relay/observations/expected_arguments.metta.
;
; Generate the proof-checker transforms once:
;   ./cetta --no-results --lang petta \
;     tools/compile_module.metta IMAGE langdef/relay/Dependent.module ExplicitPaths --proofs
;
; Run both cases (or pass `forget` or `advance` to measure one):
;   ./cetta --quiet --lang relay \
;     --relay-text image IMAGE benchmarks/relay/expected_proofs.metta [forget|advance]
!(import! &self develop (by-term))
!(import! &self identity (cong trans))
!(import! &self article)
!(import! &self guest)
!(import! &self syntax)
!(import! &self theory)
!(import! &self system)
!(import! &self str)

!(by-term &self (quote (advance
    ((a b c : Nat) (p (Id Nat a b)) (q (Id Nat b c)))
    (Id Nat (succ a) (succ c))
    (Ref trans (Ref cong (fn v (succ v)) p)
               (Ref cong (fn v (succ v)) q)))))

!(by-term &self (quote (forget
    ((a b : Nat) (p (Id Nat a b)))
    (Id Bool True True)
    (Ref cong (fn v True) p))))

(= (bad-claim forget)
   (quote (Pi Nat (Pi Nat (Pi (Id Nat (idx 1) (idx 0)) (Id Bool True False))))))
(= (bad-claim advance)
   (quote (Pi Nat (Pi Nat (Pi Nat (Pi (Id Nat (idx 2) (idx 1))
            (Pi (Id Nat (idx 2) (idx 1))
                (Id Nat (succ (idx 4)) (succ (idx 3))))))))))

!(bind! &read-image (document:text &image))
!(bind! &before-goals (system:monotonic-ns))
!(bind! &receiver (syntax:goals ExplicitPathsProofs))
!(bind! &after-goals (system:monotonic-ns))

(= (prepare $request)
   (let (Ready $send) &receiver ($send $request)))

(= (measure-case $name)
   (let* (($t0 (system:monotonic-ns))
          ($q (article:question &self (quote (Ref $name)) 5))
          ($t1 (system:monotonic-ns))
          ($cert (article:certify ExplicitPaths $q 250000))
          ($t2 (system:monotonic-ns)))
     (case $cert
       (((Certified ExplicitPathsProofs (has $proof $term $typ))
         (let* (($infer-job (prepare (quote (Infer (has $proof) 250000))))
                ($t3 (system:monotonic-ns))
                ($infer-reply (guest:replies &read-image $infer-job 2000000))
                ($t4 (system:monotonic-ns)))
           (case $infer-reply
             (((Report ((answer $rt $ra)) (Unproved $unproved) (Withheld 0) (Waiting 0))
               (let* (($x (theory:read-result $rt))
                      ($y (theory:read-result $ra))
                      ($checked (car-atom (type:check $x $y)))
                      ($t5 (system:monotonic-ns))
                      ($bad (bad-claim $name))
                      ($changed-job (prepare (quote (For (has $proof $x $bad) 250000))))
                      ($t6 (system:monotonic-ns))
                      ($changed-reply (guest:replies &read-image $changed-job 2000000))
                      ($t7 (system:monotonic-ns)))
                 (case $changed-reply
                   (((Report () (Unproved $blocked) (Withheld 0) (Waiting 0))
                     (if (and (== $x $term) (and (== $y $typ) (and (== $checked Checked) (> $blocked 0))))
                       (Case $name Checked
                         (Unproved (Good $unproved) (Changed $blocked))
                         (ElapsedNs
                           (Question (- $t1 $t0))
                           (Certify (- $t2 $t1))
                           (GoalsInfer (- $t3 $t2))
                           (RepliesInfer (- $t4 $t3))
                           (ReadCheck (- $t5 $t4))
                           (GoalsChanged (- $t6 $t5))
                           (RepliesChanged (- $t7 $t6))))
                       (Mismatch $name (EqTerm (== $x $term)) (EqType (== $y $typ))
                                 (TypeCheck $checked) (Blocked $blocked))))
                    ($wrong (UnexpectedChanged $name $wrong))))))
              ($other (UnexpectedInfer $name $other))))))
        ($bad (CertifyFailed $name $bad))))))

(= (measure $targets)
   (let $rows (map-atom $targets $name (measure-case $name))
     (Timing
       (ImageBytes (str:byte-length &read-image))
       (SyntaxGoalsInitNs (- &after-goals &before-goals))
       (TotalNs (- (system:monotonic-ns) &before-goals))
       $rows)))

!(case (system:args)
   ((() (measure (quote (forget advance))))
    (($arg)
     (let $s (str:concat $arg "")
       (if (== $s "forget") (measure (quote (forget)))
         (if (== $s "advance") (measure (quote (advance)))
           (Usage forget-or-advance)))))
    ($other (Usage forget-or-advance))))
