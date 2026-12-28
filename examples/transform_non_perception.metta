; What would be perceived if it were present, and is not perceived, is
; absent. The rule holds for every relation $R and every start $x of
; which it is known that all facts ($R $x ...) have been found. A
; finished closure says so for the starts from which it searched, one
; that ran out of rounds does not. Building a road uses up what was known
; about the old map, so roads are added with build. A new start needs no
; care: nothing is known about it yet. A new rail would need its own build.
; Run with --lang petta or --lang he, and --profile extended --no-results.
!(import! &self (library lib_transform))

(= (look $space $rounds)
   (case (saturate $space
           ((rule stay (read (Start $x)) (make (reach $x $x)))
            (rule walk (read (reach $x $y) (road $y $z)) (make (reach $x $z)))
            (rule ride (read (reach $x $y) (rail $y)) (make (reach $x (stop $y)) (rail (stop $y)))))
           $rounds)
     ((complete (let $n (transform $space (, (read (Start $x)) (absent (Perceptible reach $x)))
                                          (Perceptible reach $x) $space) complete))
      ($ran-out $ran-out))))
(= (absences $space)
   (collapse (transform $space
     (, (read (Perceptible $R $x)) (read (Asked $R $x $y)) (absent ($R $x $y)))
     (Not ($R $x $y)))))
(= (build $space $x $y)
   (let $old (collapse (transform $space (take (Perceptible reach $s)) $s))
     (let $n (transform $space () (road $x $y) $space) $old)))

!(bind! &map (new-space))
!(add-atom &map (Start here))
!(add-atom &map (road here mill))
!(add-atom &map (road mill lake))
!(add-atom &map (road there sea))
!(add-atom &map (Asked reach here lake))
!(add-atom &map (Asked reach here sea))
!(add-atom &map (Asked reach there sea))
; Nobody has looked yet: nothing follows from what is not there.
!(println! (before (absences &map)))
!(println! (looked (look &map 9)))
; Nothing is said about the journey from "there": nobody looked from there.
!(println! (after (absences &map)))
; A road to the sea. The old conclusion was about the old map.
!(println! (built (build &map lake sea)))
!(println! (unseen (absences &map)))
!(println! (looked (look &map 9)))
!(println! (again (absences &map)))

; A railway without end. No number of rounds finds all its stops.
!(bind! &rail (new-space))
!(add-atom &rail (Start here))
!(add-atom &rail (rail here))
!(add-atom &rail (Asked reach here sea))
!(println! (looked (look &rail 9)))
!(println! (endless (absences &rail)))
