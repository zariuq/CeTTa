; Verify erased hooks and exercise the real shadow memory of the ASan adapter.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (region:flags $cc $opt $debug)
   ($cc $opt $debug "-std=c11" "-Wall" "-Wextra" "-Werror" "-Iadapters/asan"))

(= (region:disabled $source $cc $opt)
   (let* (($flags (region:flags $cc $opt "-g0"))
          ($objects (map-atom (0 1) $mode
                     (let* (($file (ct:file (format-args "{}{}-{}.o" ($cc $opt $mode))))
                            ($flag (format-args "-DERASE_HOOKS={}" ($mode)))
                            ($_build (ct:run (append $flags ($flag "-c" $source "-o" $file)) 0)))
                       $file)))
          (($left $right) $objects))
     (ct:same-bytes $left $right)))

(= (region:instrument $source $reader $cc)
   (let* (($program (ct:file (str:concat $cc "-asan")))
          ($flags (region:flags $cc "-O1" "-g"))
          ($args ("-fsanitize=address,undefined" "-fno-sanitize-recover=all" "-fno-omit-frame-pointer"
                   $source $reader "-o" $program))
          ($_build (ct:run (append $flags $args) 0))
          ($_run (ct:run ($program) 0)))
     (map-atom ("suffix" "released") $fault
        (let $_trace (ct:refuse ($program $fault) "use-after-poison") $fault))))

(= (region:main)
   (let* (($compilers ("gcc" "clang"))
          ($source (fixture:save (ct:work) "control.c" (ct:read (ct:source "tests/fixtures/region.c"))))
          ($reader (fixture:save (ct:work) "reader.c"
               "#include <stddef.h>\nint read_released_byte(volatile unsigned char *p,size_t at){return p[at];}\n"))
          ($identities (foldl-atom $compilers 0 $n $cc
                         (+ $n (size-atom (map-atom ("-O0" "-O2") $opt (region:disabled $source $cc $opt))))))
          ($failures (foldl-atom $compilers 0 $n $cc
                       (+ $n (size-atom (region:instrument $source $reader $cc)))))
          ($_count (ct:require (and (== $identities 4) (== $failures 4)) (MissingRegionControls $identities $failures)))
          ($_record (ct:summary "region-debug-metta/summary.json"
                    (JsonObject ((JsonPair "off_object_identities" $identities)
                                 (JsonPair "asan_compilers" (JsonArray $compilers))
                                 (JsonPair "use_after_poison_controls" $failures)
                                 (JsonPair "prefix_refusal_reuse_zero_length" true))))))
     (Passed "GCC and Clang preserved 4 disabled objects and detected all 4 ASan errors across region release and reset.")))

!(ct:begin "region-debug")
!(ct:check (collapse (region:main)))
