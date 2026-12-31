; Closing and reopening a project must preserve precisely the chosen hint mode.
; The allocator lives in another translation unit so the extent comes from its declaration.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")
!(import! &self "native_cases.metta")

(= (hints:flags $mode)
   (let $define (format-args "-DCESTA_CHECKED_OPTIMIZE={}" ($mode))
     (append ("-std=c11" "-g0") (append (ck:strict) ($define "-I" (ct:work))))))

(= (hints:run $executable)
   (ck:execute $executable ("bounds" "overflow" "shift" "division" "require") 73 ((cwd (ct:work)))))

(= (hints:probe $program $mode)
   (let* (($expected (if (== $mode 1) "37" "18446744073709551615"))
          ($actual (str:trim (fixture:run (ct:work) ($program))))
          ($_extent (ct:require (== $actual $expected) (AllocatorExtent $program $mode $expected $actual))))
     $actual))

(= (hints:link $driver $flags $inputs $host $program)
   (ct:run (append $driver (append $flags (append $inputs ($host "-o" $program)))) 0))

(= (hints:identity (Bundle $sources $exports $host) $cc $mode $optimization)
   (let* (($stem (format-args "{}-{}{}" ($cc $mode $optimization)))
          ($plain (ct:file $stem))
          ($authored (ct:file (str:concat $stem "-authored")))
          ($flags (append (hints:flags $mode) ($optimization)))
          ($_plain (hints:link ($cc) $flags $exports $host $plain))
          ($_authored (hints:link ((ct:cesta) "cc" "--cc" $cc) $flags $sources $host $authored))
          ($_same (ct:same-bytes $plain $authored))
          ($_run1 (hints:run $plain))
          ($_run2 (hints:run $authored))
          ($sha (ct:sha256 $plain))
          ($bytes (str:byte-length (ct:read $plain))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "hints" $mode)
                  (JsonPair "optimization" $optimization) (JsonPair "sha256" $sha)
                  (JsonPair "bytes" $bytes)))))

(= (hints:controls (Bundle $_sources $exports $host) $cc $mode)
   (let* (($flags (hints:flags $mode))
          ($args (cons-atom $cc $flags))
          ($probe (ct:file (format-args "{}-{}-extent" ($cc $mode))))
          ($_build (ct:run (append $args ("-O2" (ct:file "probe.c") (ct:file "extent.c") "-o" $probe)) 0))
          ($_extent (hints:probe $probe $mode))
          ($invalid ("-UCESTA_CHECKED_OPTIMIZE" "-DCESTA_CHECKED_OPTIMIZE=2" "-fsyntax-only" (car-atom $exports)))
          ($_refused (ct:refuse (append $args $invalid) "must be 0 or 1"))
          ($sanitized (ct:file (format-args "{}-{}-sanitized" ($cc $mode))))
          ($safe (append $flags (cons-atom "-O1" (ck:sanitize))))
          ($_instrumented (hints:link ($cc) $safe $exports $host $sanitized)))
     (hints:run $sanitized)))

(= (hints:manifest)
   (str:join "\n" (
      "(cesta project/1 (out \"project-out\")"
      "      (profile checked (flags \"-std=c11\" \"-O2\" \"-g0\" \"-Wall\" \"-Wextra\" \"-Wpedantic\" \"-Werror\"))"
      "      (target suite (profile checked) (include \".\")"
      "        (sources \"ByteViews.cesta\" \"Owners.cesta\" \"Extra.cesta\" \"runtime.c\"))"
      "      (target probe (profile checked) (include \".\") (sources \"probe.c\" \"extent.c\")))"
      "")))

(= (hints:project $cc $mode)
   (let* (($work (ct:work))
          ($build ((ct:cesta) "build" "-C" $work "--cc" $cc))
          ($command (if (== $mode 1) (append $build ("--checked-hints")) $build))
          ($_build (fixture:run $work $command))
          ($probe "project-out/probe/probe")
          ($suite "project-out/suite/suite")
          ($extent (hints:probe (ct:file $probe) $mode))
          ($_run (ck:execute (ct:file $suite) ("bounds") 73 ((cwd $work))))
          ($dest (ct:file (format-args "export-{}-{}" ($cc $mode))))
          ($_export (fixture:run $work (append $command ("--export-c" $dest))))
          ($_make (fixture:run $work ("make" "-C" $dest (str:concat "CC=" $cc) "-j1")))
          ($_identity (map-atom ($probe $suite) $file
                         (ct:same-bytes (ct:file $file) (fixture:path $dest $file))))
          ($_probe (hints:probe (fixture:path $dest $probe) $mode)))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "hints" $mode) (JsonPair "probe_extent" $extent)))))

(= (hints:main)
   (let* (($examples (map-atom ("ByteViews" "Owners") $name ($name (ck:example $name))))
          ($inputs (append $examples (("Extra" (ck:copy "Extra.cesta")))))
          ($host (ck:save "runtime.c" (ct:read (ck:fixture "byte_views.c"))))
          ($bundle (ck:bundle $inputs false $host))
          ($_allocator (ck:copy "extent.c"))
          ($_probe (ck:save "probe.c" (ct:read (ck:fixture "extent_probe.c"))))
          ($modes (("gcc" 0) ("gcc" 1) ("clang" 0) ("clang" 1)))
          ($rows (foldl-atom $modes () $results ($cc $mode)
                   (let* (($builds (map-atom ("-O2" "-O3") $opt (hints:identity $bundle $cc $mode $opt)))
                          ($_controls (hints:controls $bundle $cc $mode)))
                     (append $results $builds))))
          ($_copy (map-atom $examples ($name $source)
                    (ck:save (str:concat $name ".cesta") (ct:read $source))))
          ($_project (ck:save "cesta.project" (hints:manifest)))
          ($transitions (foldl-atom ("gcc" "clang") () $all $cc
                          (append $all (map-atom (0 1 0) $mode (hints:project $cc $mode)))))
          ($_count (ct:require (and (== (size-atom $rows) 8) (== (size-atom $transitions) 6))
                               (MissingHintBuilds $rows $transitions)))
          ($count (size-atom $modes))
          ($sha (ct:sha256 (ct:cesta)))
          ($_summary (ct:summary "checked-hints-metta/summary.json"
                    (JsonObject ((JsonPair "compiler_sha256" $sha)
                                 (JsonPair "builds" (JsonArray $rows))
                                 (JsonPair "project_builds" (JsonArray $transitions))
                                 (JsonPair "extent_probes" $count)
                                 (JsonPair "sanitizer_builds" $count)
                                 (JsonPair "invalid_modes_refused" $count))))))
     (Passed "GCC and Clang checked 8 export identities, 120 runtime controls, 4 allocator extents, 4 invalid modes and 6 project hint transitions.")))

!(ct:begin "checked-hints")
!(ct:check (collapse (hints:main)))
