; The host compares checked packing with byte extraction and checked
; decimal and hexadecimal output with the C library's formatting.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")

(= (libraries:main)
   (let* (($sanitize (ck:sanitizers))
          ($inputs (map-atom ("PackedWords" "FormatBytes") $name ($name (ck:example $name))))
          ($bundle (ck:bundle $inputs false (ck:copy "packed_words.c")))
          ($faults ("packing" "format" "metadata"))
          ($_builds (ck:builds $bundle () $faults 78))
          ($_san (if $sanitize (ck:sanitized $bundle () () 78) true))
          ($packing (* 9 2048))
          ($formats (* 3 8192))
          ($_record (ck:summary "libraries" $sanitize ((JsonPair "packing_cases" $packing)
                                                      (JsonPair "format_cases" $formats)))))
     (Passed (format-args "GCC and Clang passed {} packing cases and {} format cases per run, metadata checks and expected traps."
                          ($packing $formats)))))

!(ct:begin "checked-libraries")
!(ct:check (collapse (libraries:main)))
