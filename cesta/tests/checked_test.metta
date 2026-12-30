; Shared checked-C input, export and execution helpers.
(= (ck:fixture $name) (ct:source (str:concat "tests/checked/" $name)))
(= (ck:example $name) (ct:source (format-args "checked/examples/{}.cesta" ($name))))
(= (ck:save $name $text)
   (let* (($path (ct:file $name)) ($_save (ct:write $path $text))) $path))
(= (ck:copy $name) (ck:save $name (ct:read (ck:fixture $name))))

(= (ck:sanitizers)
   (case (map-atom (cdr-atom (system:args)) $arg (str:concat $arg ""))
     ((() false)
      (("--sanitizers") true)
      ($opts (ct:fail (UnknownCheckedOptions $opts))))))

(= (ck:output $path $operation $file)
   (ct:run ((ct:cesta) "checked" $operation $path "-o" (ct:file $file)) 0))

(= (ck:prepare ($name $source) $inspect)
   (let* (($cesta (ct:cesta))
          ($export (ct:file (str:concat $name ".c")))
          ($_check (if $inspect (ct:run ($cesta "checked" "check" $source) 0) true))
          ($_header (ck:output $source "header" (str:concat $name ".h")))
          ($_plan (if $inspect (ck:output $source "plan" (str:concat $name ".plan")) true))
          ($_compile (ct:run ($cesta "export-c" $source "-o" $export "--") 0))
          ($_again (if $inspect
                      (let ($text $_err) (ct:run ($cesta "export-c" $source "--") 0)
                        (ct:require (and (== $text (ct:read $export)) (not (ct:contains $text "#line")))
                                    (ExportChanged $name)))
                      true)))
     ($source $export)))

(= (ck:bundle $inputs $inspect $host)
   (let* (($files (map-atom $inputs $row (ck:prepare $row $inspect)))
          ($source (map-atom $files ($a $_b) $a))
          ($exports (map-atom $files ($_a $b) $b)))
     (Bundle $source $exports $host)))

(= (ck:compile $driver $flags $sources $host $binary)
   (let* (($args (append $driver (append $flags ("-I" (ct:work)))))
          ($program (append $sources ($host "-o" $binary))))
     (ct:run (append $args $program) 0)))

(= (ck:execute $binary $faults $code $options)
   (let $_ok (ct:run-options ($binary) $options 0)
     (map-atom $faults $fault (ct:run-options ($binary $fault) $options $code))))

(= (ck:strict) ("-Wall" "-Wextra" "-Wpedantic" "-Werror"))
(= (ck:sanitize) ("-fsanitize=address,undefined" "-fno-sanitize-recover=all"))
(= (ck:sanitizer-env)
   (let $others (filter-atom (system:environ) ($name $_value) (not (== $name "ASAN_OPTIONS")))
     ((env (cons-atom ("ASAN_OPTIONS" "detect_leaks=1:abort_on_error=1") $others)))))

(= (ck:native (Bundle $_source $exports $host) $extra $faults $code $cc $opt)
   (let* (($binary (ct:file (str:concat $cc $opt)))
          ($flags (append ("-std=c11" $opt) (append $extra (ck:strict))))
          ($_build (ck:compile ($cc) $flags $exports $host $binary))
          ($_run (ck:execute $binary $faults $code ((cwd (ct:work))))))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "optimization" $opt) (JsonPair "native" true)))))

(= (ck:authored (Bundle $source $_exports $host) $cc)
   (let* (($binary (ct:file (str:concat $cc "-authored")))
          ($flags (append ("-std=c11" "-O2") (ck:strict)))
          ($_build (ck:compile ((ct:cesta) "cc" "--cc" $cc) $flags $source $host $binary)))
     (ct:run-options ($binary) ((cwd (ct:work))) 0)))

(= (ck:builds $bundle $extra $faults $code)
   (let* (($builds (foldl-atom ("gcc" "clang") () $all $cc
              (let* (($rows (map-atom ("-O0" "-O2") $opt
                               (ck:native $bundle $extra $faults $code $cc $opt)))
                     ($_authored (ck:authored $bundle $cc)))
                (append $all $rows))))
          ($_all (ct:require (== (size-atom $builds) 4) (MissingBuilds $builds))))
     $builds))

(= (ck:sanitized (Bundle $_source $exports $host) $warnings $faults $code)
   (let* (($binary (ct:file "sanitized"))
          ($flags (append ("-std=c11" "-O1" "-g") (append $warnings (ck:sanitize))))
          ($_build (ck:compile ("clang") $flags $exports $host $binary)))
     (ck:execute $binary $faults $code ((cwd (ct:work))))))

(= (ck:summary $name $sanitizers $fields)
   (let* (($hash (ct:sha256 (ct:cesta)))
          ($meta ((JsonPair "binary_sha256" $hash) (JsonPair "sanitizers" $sanitizers)))
          ($entries (append $meta $fields)))
     (ct:summary (format-args "checked-{}-metta/summary.json" ($name)) (JsonObject $entries))))
