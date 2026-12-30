; Generate three octal digits for every byte. The two forms are also
; checked by indexing them at runtime in the compiled C program.
!(import! &self "cesta_test.metta")

(= (literal:octets)
   (let $digits (0 1 2 3 4 5 6 7)
     (foldl-atom (0 1 2 3) () $all $high
       (foldl-atom $digits $all $row $mid
         (append $row (map-atom $digits $low (format-args "\\{}{}{}" ($high $mid $low))))))))

(= (literal:source)
   (let* (($bytes (literal:octets))
          ($_width (ct:require (== (size-atom $bytes) 256) "octal byte count"))
          ($string (str:join "" $bytes))
          ($chars (str:join "," (map-atom $bytes $byte (format-args "(unsigned char)'{}'" ($byte))))))
     (str:join "" ("extern int putchar(int);\n"
                   "static const unsigned char text[]=\"" $string "\";\n"
                   "static const unsigned char chars[]={ " $chars " };\n"
                   "int main(void){for(unsigned i=0;i<256;++i)"
                   "if(text[i]!=i||chars[i]!=i)return 1;"
                   "putchar('O');putchar('K');putchar('\\n');return 0;}\n"))))

(= (literal:compile $cc $directory)
   (let* (($source (ct:file (str:concat $directory "/payload.c")))
          ($object (ct:file (format-args "{}/{}.o" ($directory $cc))))
          ($_compile (ct:clean-run ($cc "-std=c11" "-O2" "-g0" "-Wall" "-Wextra" "-Werror"
                                    "-c" $source "-o" $object))))
     $object))

(= (literal:compiler $cc)
   (let* (($original (literal:compile $cc "baseline"))
          ($printed (literal:compile $cc "printed"))
          ($_identical (ct:same-bytes $original $printed))
          ($digest (ct:sha256 $original))
          ($program (ct:file $cc))
          ($_link (ct:clean-run ($cc $printed "-o" $program)))
          ($out (ct:clean-run ($program)))
          ($_bytes (ct:require (== $out "OK\n") ($cc "wrong C literal bytes" $out))))
     (JsonObject ((JsonPair "compiler" $cc)
                  (JsonPair "string_bytes" 256)
                  (JsonPair "character_bytes" 256)
                  (JsonPair "literal_spelling_preserved" True)
                  (JsonPair "tree_roundtrip" True)
                  (JsonPair "object_sha256" $digest)
                  (JsonPair "output" $out)))))

(= (literal:main)
   (let* (($cesta (ct:cesta))
          ($grammar (ct:source "build/C11.cf"))
          ($profile (ct:source "grammar/C11.profile"))
          ($source (ct:file "baseline/payload.c"))
          ($printed (ct:file "printed/payload.c"))
          ($tree (ct:file "payload.csexp"))
          ($_baseline (ct:mkdir (ct:file "baseline")))
          ($_printed (ct:mkdir (ct:file "printed")))
          ($_source (ct:write $source (literal:source)))
          ($ast (ct:clean-run ($cesta "read" $grammar $source "TranslationUnit" $profile)))
          ($_tree (ct:write $tree $ast))
          ($text (ct:clean-run ($cesta "write" $grammar $tree "TranslationUnit" $profile)))
          ($_emit (ct:write $printed $text))
          ($again (ct:clean-run ($cesta "read" $grammar $printed "TranslationUnit" $profile)))
          ($_roundtrip (ct:require (== $again $ast) "literal spelling or tree changed across codecs"))
          ($rows (map-atom ("gcc" "clang") $cc (literal:compiler $cc)))
          ($_summary (ct:summary "literal-bytes/summary.json" (JsonArray $rows))))
     (Passed "All 256 string and character bytes survived the codecs, native object comparisons and executions.")))

!(ct:begin "literal-bytes")
!(ct:check (collapse (literal:main)))
