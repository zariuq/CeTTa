; Compare declarations as the reader sees them, before translation. An extra
; compiled helper for a guard is not an extra source rule. Origins can vary
; with the importing file. All declaration bodies and their order must agree.
!(import! &self "trials.metta")

(= (zoo:label (dinference $name $_context $_premises $_goal)) $name)
(= (zoo:label (drewrite (rewrite $name $_context $_premises $_lhs $_rhs $_binding))) $name)

(= (zoo:delta $name LNil $new)
   (let $bodies (gslt:list-to-tuple $new)
     (map-atom $bodies $body (zoo:one $name (collapse (zoo:label $body))))))
(= (zoo:delta $name (LCons $decl $more) $new)
   (case $new
     (((LCons $next $rest)
       (if (== $decl $next) (zoo:delta $name $more $rest)
           (zoo:fail ($name changed $decl to $next))))
      ($bad (zoo:fail ($name lost $decl))))))

(= (zoo:audit-one $path $base ($name $rules))
   (let* (($items (zoo:one $name (collapse (zoo:bodies $path $name))))
          ($actual (zoo:one $name (collapse (zoo:delta $name $base $items)))))
     (if (and (<= (size-atom $rules) 2) (== $rules $actual))
         pass
         (zoo:fail ($name expected-extra-rules $rules got $actual)))))

(= (zoo:audit-family $family)
   (let* (($path (zoo:path $family))
          (($source $original $worlds) (zoo:family $family))
          ($base (zoo:one $original (collapse (zoo:bodies $source $original))))
          ($checks (map-atom $worlds $world (zoo:one $world (collapse (zoo:audit-one $path $base $world)))))
          ($n (zoo:coverage $family $worlds $checks)))
     (println! (PASS $family $n))))

!(zoo:main zoo:audit-family (system:args))
