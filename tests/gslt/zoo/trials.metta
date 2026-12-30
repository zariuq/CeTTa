!(import! &self (library gslt_petta))
!(import! &self (library system))
!(import! &self "families.metta")

(= (zoo:fail $why)
   (let $_ (println! (FAIL $why)) (system:exit 1)))

; Do not let a silent refusal or a second answer skip a test.
(= (zoo:one $where $results)
   (case $results ((($result) $result) ($other (zoo:fail ($where expected-one got $other))))))

(= (zoo:bodies $path $name)
   (case (gslt:read-theory-in $path $name LNil)
     (((gslt:theory-document $_name (gvalue $items $_exports $_origins $_collections $_bare) $_blocks)
       (gslt:declaration-bodies $items))
      ($bad (zoo:fail (reading $name $bad))))))

(= (zoo:install $path $name)
   (let* (($program (zoo:one (compile $name) (collapse (gslt:to-metta $path $name LNil))))
          ($done (zoo:one (install $name) (collapse (gslt:define &self $program)))))
     (if (== $done defined) $name (zoo:fail ($name $done)))))

(= (zoo:ask $name $goal)
   (let* ((($port $args) (decons-atom $goal))
          ($run (str:string->symbol (str:join "" ($name ":" $port)))))
     (case $args
       ((($x) (collapse ($run $x)))
        (($x $y) (collapse ($run $x $y)))
        ($other (zoo:fail (unknown-arity $goal)))))))

(= (zoo:expected $name $default $changes)
   (if (== $changes ()) $default
       (let (($here $bag) $more) (decons-atom $changes)
         (if (== $name $here) $bag (zoo:expected $name $default $more)))))

; Compare complete bags. In particular (True), (), and (("Bag")) are different.
(= (zoo:check $name ($goal $default $changes))
   (let* (($want (zoo:expected $name $default $changes))
          ($got (zoo:one ($name $goal) (collapse (zoo:ask $name $goal)))))
     (if (binding:same (collection:bag $want) (collection:bag $got))
         pass
         (zoo:fail ($name $goal expected $want got $got)))))

(= (zoo:coverage $where $cases $results)
   (let $n (size-atom $cases)
     (if (and (> $n 0) (== $n (size-atom $results))) $n
         (zoo:fail ($where expected $n results $results)))))

(= (zoo:run-rows $name $rows)
   (let $checks (map-atom $rows $row (zoo:one ($name $row) (collapse (zoo:check $name $row))))
     (zoo:coverage $name $rows $checks)))

(= (zoo:test-world $path ($name $rules) $rows)
   (let $installed (zoo:install $path $name)
     (zoo:run-rows $installed $rows)))

(= (zoo:test-family $family)
   (let* (($path (zoo:path $family))
          (($_source $_baseline $worlds) (zoo:family $family))
          ($rows (zoo:rows $family))
          ($counts (map-atom $worlds $world (zoo:one $world (collapse (zoo:test-world $path $world $rows)))))
          ($n (zoo:coverage $family $worlds $counts)))
     (println! (PASS $family $n (size-atom $rows)))))

(= (zoo:choose $arg)
   (let $name (str:concat $arg "")
     (if (gslt:member $name (gslt:tuple-list (zoo:families)))
         $name (zoo:fail (unknown-family $name)))))

(= (zoo:main $test $args)
   (let* (($families (if (== $args ()) (zoo:families) (map-atom $args $arg (zoo:choose $arg))))
          ($results (map-atom $families $family (zoo:one $family (collapse ($test $family)))))
          ($n (zoo:coverage $test $families $results)))
     (println! (ZOO $test $n))))
