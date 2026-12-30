; Each row gives the executable name, exact output and source grammar.
(= (example:programs)
   (("unsigned-array" "10\n" "C11")
    ("malloc-list" "7\n" "C11")
    ("function-pointers" "13\n" "C11")
    ("bitfields-designated" "10\n" "C11")
    ("generic-static-assert" "11\n" "C11")
    ("gnu-statement-expression" "12\n" "CGNU")))

(= (example:execute $program $expected)
   (let* (($out (ct:clean-run ($program)))
          ($_exact (ct:require (== $out $expected)
                    (execution $program expected $expected got $out))))
     $out))

(= (example:path $dir ($name $_expected $_grammar))
   (format-args "{}/{}" ($dir $name)))

; fs:metadata exposes identity and size. stat also gives subsecond mtimes.
(= (example:stamps $dir)
   (let* (($programs (map-atom (example:programs) $row (example:path $dir $row)))
          (($stamps $_err) (ct:run (append ("stat" "-c" "%n %y" "--") $programs) 0)))
     $stamps))

(= (example:make $project $cc $dir $options)
   (let* (($tool (str:concat "CESTA=" (ct:cesta)))
          ($compiler (str:concat "CC=" $cc))
          ($build (str:concat "BUILD=" $dir))
          ($cmd (append ("make" "-C" $project $compiler $tool $build) $options))
          (($log $_err) (ct:run $cmd 0)))
     $log))

(= (example:summary $path $gcc $clang)
   (let* (($rows (append $gcc $clang))
          ($_size (ct:require (== (size-atom $rows) 12) (missing-runs $path))))
     (ct:summary $path (JsonArray $rows))))
