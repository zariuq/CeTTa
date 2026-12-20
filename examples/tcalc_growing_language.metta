; Run from the repository root with ./cetta examples/tcalc_growing_language.metta
!(import! &self "../lib/tcalc_gslt_growth.metta")

(= (garden) (stage "examples/Garden.module" "Growing"))
(= (in-spring) (arrows (arrow (garden) (grow "Spring"))))
(= (plant $x) (at (garden) "Plant" $x))
(= (bud) (plant ("Bud" ("Seed"))))

; A positive answer carries a path. A negative carries two disjoint
; regions. In both cases the receiver supplies the language again.
(= (observe-garden $arrows $destination)
   (let* (($goal (plant $destination))
          ($proof (gslt:search-transform-diagram $arrows (bud) $goal LNil (rounds 0 4 500))))
     (case $proof
       (((not-yet $n) (not-yet $n))
        ($evidence (gslt:check-transform-diagram $arrows (bud) $goal $evidence LNil 1000))))))

; Every growth step puts another binder inside the bud.
!(observe-garden (arrows) ("Flower"))
; The extension permits blooming.
!(observe-garden (in-spring) ("Flower"))
; Neither stage nor any route between them can produce ash.
!(observe-garden (in-spring) ("Ash"))
