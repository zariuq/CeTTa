; Run from the repository root with ./cetta examples/tcalc_modal_growth.metta
!(import! &self "../lib/tcalc_gslt_modal_maps.metta")

(= (garden:bud $stage)
   (at (stage "examples/Garden.module" $stage) "Plant" ("Bud" ("Seed"))))
(= (garden:before) (garden:bud "Growing"))
(= (garden:after) (garden:bud ("Spring" "Growing")))

; Keep the old proof and move it along the extension. An uncovered
; successor leaves a question for the new language to answer.
(: garden:follow (-> Atom %Undefined%))
(= (garden:follow $question)
   (let* (($old (gslt:observe-transform-modal declared (garden:before) $question LNil 2000))
          ($new (gslt:transport-transform-modal (via (grow "Spring")) declared
                  (garden:before) $question $old LNil 4000)))
     (case $new
       (((modal pending $reason $where)
         (let $fresh (gslt:observe-transform-modal declared (garden:after) $question LNil 2000)
           (reconsidered $reason
             (gslt:check-transform-modal declared (garden:after) $question $fresh LNil 4000))))
        ($evidence (carried (gslt:check-transform-modal declared (garden:after) $question $evidence LNil 4000)))))))

; Grow still witnesses that a successor can be a bud.
!(garden:follow (dia (is (point "Plant" ("Bud" ("Branch" (z. ("Pair" z ("Seed")))))))))
; Spring adds Bloom. The new counterexample goes to Flower.
!(garden:follow (box (not (is (point "Plant" ("Flower"))))))
; A new alternative can also leave a universal answer true.
!(garden:follow (box top))
