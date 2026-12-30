; Two substitutions, changed independently. Check the actual declaration
; differences before observing any answers, including the two mixed cases.
!(import! &self "trials.metta")

(= (hold:path) "tests/gslt/zoo/Substitution.module")
(= (hold:changed LNil LNil) ())
(= (hold:changed (LCons $a $left) (LCons $b $right))
   (let $tail (hold:changed $left $right)
     (if (== $a $b) $tail
         (case ($a $b)
           ((((dinference $old $_c $_p $_g) (dinference $new $_d $_q $_h))
             (cons-atom ($old $new) $tail))
            ($bad (zoo:fail (unexpected-change $bad))))))))

(= (hold:quote $n $bit)
   (if (<= $n 0) $bit ("Quote" (hold:quote (- $n 1) $bit))))
(= (hold:bind $term) ("Bind" $term (binding:scope (idx 0))))
(= (hold:case $term) ("Case" $term ("BindArm" (binding:scope (idx 0)) ("NoArms"))))

; Observe both the intermediate value and what the surrounding If sees.
(= (hold:observe $name ($term $expected))
   (let* (($bit (if (binding:same $expected ("True")) ("True") ("False")))
          ($rows ((("value" $term) ($expected) ())
                  (("value" ("If" $term ("True") ("False"))) ($bit) ()))))
     (zoo:run-rows $name $rows)))

(= (hold:sum $counts)
   (if (== $counts ()) 0
       (let ($n $tail) (decons-atom $counts) (+ $n (hold:sum $tail)))))

; Evaluating the producer removes one quote. A raw substitution consumes
; another on the read. The two identity bodies work in either nesting order.
(= (hold:at-depth $name $bind $arm $bit $n)
   (let* (($term (hold:quote $n $bit))
          ($k (- $n 1))
          ($both (hold:quote (- (- $k $bind) $arm) $bit))
          ($cases (((hold:bind $term) (hold:quote (- $k $bind) $bit))
                   ((hold:case $term) (hold:quote (- $k $arm) $bit))
                   ((hold:case (hold:bind $term)) $both)
                   ((hold:bind (hold:case $term)) $both)))
          ($counts (map-atom $cases $pair (zoo:one $name (collapse (hold:observe $name $pair))))))
     (hold:sum $counts)))

(= (hold:corner $base ($name $bind $arm $rules))
   (let* (($decls (zoo:one $name (collapse (zoo:bodies (hold:path) $name))))
          ($actual (zoo:one $name (collapse (hold:changed $base $decls)))))
     (if (== $rules $actual)
         (let* (($installed (zoo:install (hold:path) $name))
                ($counts (map-atom (0 1 2 3 4 5) $n
                  (+ (hold:at-depth $installed $bind $arm ("True") $n)
                     (hold:at-depth $installed $bind $arm ("False") $n)))))
           (hold:sum $counts))
         (zoo:fail ($name expected $rules got $actual)))))

(= (hold:witness ($name $_bind $_arm $_rules))
   (let* (($arg (hold:quote 3 ("True")))
          ($test (hold:case (hold:bind $arg)))
          ($goal ("value" ("If" $test ("True") ("False")))))
     (zoo:one $name (zoo:ask $name $goal))))

!(let* (($base (zoo:one held (collapse (zoo:bodies (hold:path) "Held"))))
        ($b ("SequenceStep" "SequenceStepHE"))
        ($a ("ArmMatchBind" "ArmMatchBindHE"))
        ($corners (("Held" 0 0 ()) ("RawBind" 1 0 ($b)) ("RawCase" 0 1 ($a)) ("RawBoth" 1 1 ($b $a))))
        ($counts (map-atom $corners $entry (zoo:one $entry (collapse (hold:corner $base $entry)))))
        ($three (map-atom $corners $corner (hold:witness $corner))))
   (if (and (== $counts (96 96 96 96)) (== $three (("False") ("False") ("False") ("True"))))
       (println! (PASS substitution $counts $three))
       (zoo:fail (substitution $counts $three))))
