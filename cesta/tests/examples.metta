; Direct S-expression builds and the ordinary Make project exercise
; separate compiler entry points on every example.
!(import! &self "cesta_test.metta")
!(import! &self "example_programs.metta")

(= (example:direct $cc ($name $expected $grammar))
   (let* (($tool (ct:cesta))
          ($table (format-args "build/{}.cf" ($grammar)))
          ($source (format-args "examples/{}.csexp" ($name)))
          ($profile (format-args "grammar/{}.profile" ($grammar)))
          ($exe (ct:file (format-args "direct-{}-{}" ($cc $name))))
          ($_compiled (ct:clean-run ($tool "build" $table $source "TranslationUnit" $profile
                                    "-o" $exe "--cc" $cc "--" "-O2" "-g0" "-Wall" "-Wextra" "-Werror")))
          ($out (example:execute $exe $expected)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "program" $name)
                  (JsonPair "output" $out) (JsonPair "exit" 0)))))

(= (example:made $cc $dir ($name $expected $_grammar))
   (let* (($exe (format-args "{}/{}" ($dir $name)))
          ($out (example:execute $exe $expected)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "program" $name)
                  (JsonPair "output" $out)))))

(= (example:ordinary $cc)
   (let* (($dir (ct:file (str:concat "ordinary-" $cc)))
          ($_build (example:make "examples" $cc $dir ()))
          ($rows (map-atom (example:programs) $row (example:made $cc $dir $row)))
          ($before (example:stamps $dir))
          ($second (example:make "examples" $cc $dir ()))
          ($_quiet (ct:require (not (ct:contains $second " cc --cc ")) (unexpected-recompile $cc $second)))
          ($_unchanged (ct:require (== $before (example:stamps $dir)) (relinked $cc))))
     $rows))

(= (example:suite)
   (let* (($gcc (map-atom (example:programs) $row (example:direct "gcc" $row)))
          ($clang (map-atom (example:programs) $row (example:direct "clang" $row)))
          ($_direct (example:summary "examples/summary.json" $gcc $clang))
          ($make-gcc (example:ordinary "gcc"))
          ($make-clang (example:ordinary "clang"))
          ($_ordinary (example:summary "examples/make-summary.json" $make-gcc $make-clang)))
     (Passed "Cesta examples passed 12 direct builds and 12 Make builds, executions and unchanged rebuild checks")))

!(ct:begin "examples")
!(ct:check (collapse (example:suite)))
