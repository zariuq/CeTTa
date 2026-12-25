; Invoke with --relay-input preamble, --relay-input graphs and
; --relay-input tower. Mathematical assumptions come from the supplied
; signature, not from the names in this file.
!(import! &self hotg)
!(import! &self egal)
!(import! &self set)
!(import! &self set (hotg:power-claim))
!(import-as! &self set-reading reading)
!(import! &self theory)
!(import-as! &self megalodon mg)
!(bind! &zero-set (set:empty))
!(bind! &one-set (set:pair &zero-set &zero-set))
!(set:member &one-set (set:power &one-set))
!(set:equal (set:union &one-set) &zero-set)
!(bind! &two-cycle (Picture 0 ((1) (0))))
!(set:interpret &two-cycle foundation)
!(set:equal (set:interpret &two-cycle aczel) (set:interpret (Picture 0 ((0))) aczel))

!(let* ((($tag $t $authority verified $summary $entries)
             (mg:check-document (&preamble) &graphs ((theory egal) forbid-holes)))
        ($criterion (hotg:decoration $t &two-cycle)))
    (Graphs $summary
      (hotg:transfer $t $criterion)
      (hotg:transfer $t (hotg:law $t "native_vs_interpreted"))))
!(let* ((($tag $t $authority verified $summary $entries)
             (mg:check-document (&preamble) &tower ((theory egal) forbid-holes)))
        ($result (hotg:power $t)))
    (Tower $summary
       (== (mg:proposition $result) (hotg:power-goal $t))
       (hotg:transfer $t $result)
       (hotg:transfer $t (hotg:law $t "two_domains_counterexample"))))

; The same Foundation article is replayed in the larger HOTG rulebook.
; Transfer the power enclosure as a proof, independently of hotg:power.
; Do not turn the graph interpretation of a loop into native membership.
!(let* ((($tag $t $authority verified $summary $entries)
             (mg:check-document (&preamble) &tower ((theory egal) forbid-holes)))
        ($noLoop (set:no-self-members))
        ($foundation (theory:article (theory:derive Foundation $noLoop 5000)))
        ((Related $induction $result) (egal:replay $t $noLoop $foundation 5000))
        ($power (hotg:power-claim))
        ((Related $article $bound) (egal:prove $t $power 5000))
        ; The same article under arbitrary membership, universe, and
        ; power operations. Return the laws needed in this reading.
        ((Under $context $term $goal) (reading:replay $power $article 5000))
        ($loop (set:loop-claim EmptySet))
        ($decoration (theory:article (theory:derive Aczel $loop 5000))))
    (Crossing
       (theory:replay Foundation $noLoop $induction 5000)
       (hotg:transfer $t $result)
       (theory:replay HOTG $power $article 5000)
       (== (mg:proposition $bound) (hotg:power-goal $t))
       (hotg:transfer $t $bound)
       (Uses (reading:laws-used $context)
          (theory:check Dependent (quote (checks $term $goal)) 500000))
       (theory:replay Aczel $loop $decoration 5000)
       (egal:replay $t $loop $decoration 5000)))
