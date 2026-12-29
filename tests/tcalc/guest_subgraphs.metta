; --lang petta --no-results tests/tcalc/guest_subgraphs.metta
; Inspect eligibility and plan sharing separately. The cold branch of
; mil-nat:get-cached-plan creates a plan-entry after planning a judgment.
!(import! &self "../../lib/metta_il.metta")
!(import! &self system)

(= (reuse:count)
   (size-atom (collapse (match &mil-native-cache (plan-entry $owner "doubleNat" $body) ok))))

(= (reuse:ask $program)
   (case (mil:infer $program 200 doubleNat (("Succ" ("Zero"))))
     (((MilCompleteV1 (("Succ" ("Succ" ("Zero")))) (cons stats $entries))
       (mil-svc:find-stat lane $entries unknown))
      ($other (incomplete $other)))))

(= (reuse:tag $program)
   (case (mil:infer $program 200 tagOf (("T2")))
     (((MilCompleteV1 (($answer)) (cons stats $entries))
       (tag $answer (mil-svc:find-stat lane $entries unknown)))
      ($other (incomplete $other)))))

!(let* (($p (mil:load-module "tests/metta_il/fixtures/mixed_subgraph.module" "Mixed" LNil))
        ($before (reuse:ask $p))
        ($first (reuse:count))
        ($old (reuse:tag $p))
        ($q (mil:revise $p (add-ir (mil:clause "AddTag" () () (mil:query "knownTag" ((mil:app "T2" ())))))))
        ($warm (reuse:count))
        ($after (reuse:ask $q))
        ($tags ($old (reuse:tag $q) (reuse:tag $p) (reuse:tag $q)))
        ($expected ((tag "Fallback" native-R2) (tag "Known" native-R2)
                    (tag "Fallback" native-R2) (tag "Known" native-R2)))
        ($last (reuse:count))
        ($_edit (println! (tagOf $tags)))
        ($_details (println! (doubleNat (lanes $before $after) (entries $first $warm $last)))))
   (if (and (== $tags $expected)
            (and (and (== $before native-R0) (== $after native-R0))
                 (and (== $first 1) (and (== $warm $first) (== $last $first)))))
       (println! (PASS reuse))
       (let $_ (println! (FAIL reuse)) (system:exit 1))))
