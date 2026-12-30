; The enumerator supplies ground questions as data. Each observation uses
; the same module reader, translator and evaluator as the fixed witnesses.
!(import! &self "trials.metta")

(= (zoo:observe $name ($id $goal))
   (let* (($answers (zoo:one ($name $id) (collapse (zoo:ask $name $goal))))
          ($bag (collection:bag $answers)))
     (println! (answer $name $id $bag))))

(= (zoo:search-world $path ($name $_rules) $questions)
   (let* (($installed (zoo:install $path $name))
          ($results (map-atom $questions $q (zoo:observe $installed $q))))
     (zoo:coverage $name $questions $results)))

(= (zoo:search ($family $questions))
   (let* (($path (zoo:path $family))
          (($_source $_base $worlds) (zoo:family $family))
          ($runs (map-atom $worlds $world (zoo:search-world $path $world $questions)))
          ($n (zoo:coverage $family $worlds $runs)))
     (println! (searched $family $n (size-atom $questions)))))

!(let $args (system:args)
   (map-atom $args $arg (zoo:search (parse (str:concat $arg "")))))
