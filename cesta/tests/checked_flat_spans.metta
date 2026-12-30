; A firing can publish into its own input. Compare both the destination
; and scratch space after 4096 overlap, rejection and empty cases.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")

(= (flat:assembly)
   (case (map-atom (cdr-atom (system:args)) $arg (str:concat $arg ""))
     ((() ())
      (("--assembly" $file)
       (let $_present (ct:require (fs:exists $file) (MissingAssembly $file))
         (cons-atom (fs:canonical-path $file) ())))
      ($args (ct:fail (UnknownAssemblyOption $args))))))

(= (flat:run $cc $san $host $export $assembly)
   (let* (($file (ct:file (str:concat $cc (if $san "-san" "-plain"))))
          ($base ($cc "-std=c11" "-Wall" "-Wextra" "-Werror" "-O2" "-I" (ct:work)))
          ($flags (if $san (append $base (append (ck:sanitize) ("-fno-pie" "-no-pie"))) $base))
          ($options (if (== $assembly ()) $flags (append $flags ("-DWITH_ASSEMBLY"))))
          ($inputs (append ($host $export) $assembly))
          ($_build (ct:run (append $options (append $inputs ("-o" $file))) 0))
          ($controls (ck:execute $file ("bounds") 73 (ck:sanitizer-env))))
     (ct:require (== (size-atom $controls) 1) (MissingBoundsControl $cc $san))))

(= (flat:main)
   (let* (($assembly (flat:assembly))
          ($source (ck:example "FlatFire"))
          ($host (ck:copy "flat_spans.c"))
          ($export (ct:file "flat.c"))
          ($_header (ck:output $source "header" "flat.h"))
          ($_export (ct:run ((ct:cesta) "export-c" $source "-o" $export "--plan" (ct:file "flat.plan")) 0))
          ($builds (map-atom ("gcc" "clang") $cc (map-atom (false true) $san
                      (flat:run $cc $san $host $export $assembly))))
          ($_all (ct:require (== $builds ((true true) (true true))) (MissingFlatBuilds $builds)))
          ($native (if (== $assembly ()) "" " The reference assembly also agreed.")))
     (Passed (str:concat "Four GCC and Clang builds passed 4096 overlap cases each, modular offsets and bounds traps." $native))))

!(ct:begin "checked-flat-spans")
!(ct:check (collapse (flat:main)))
