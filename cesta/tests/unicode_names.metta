; The spelling of an identifier can change length. Look up its offset
; by counting the emitted bytes preceding it, including earlier Unicode.
!(import! &self "cesta_test.metta")

(= (names:before $text $needle)
   (case (str:split $needle $text)
     (((cons $prefix (cons $_ $_tail)) $prefix)
      ($_ (ct:fail (MissingSpelling $needle))))))

(= (names:origin $cc $source $output $map)
   (let* (($needle (if (== $cc "gcc") "\\U000003b4" "δ"))
          ($start (str:byte-length (names:before $output $needle)))
          ($width (str:byte-length $needle))
          ($prior (names:before (ct:read $source) "int \\u03b4 ="))
          ($_anchor (ct:require (str:ends-with $prior "\n") "delta declaration moved from column one"))
          ($line (size-atom (str:split "\n" $prior)))
          ($head (format-args "{} {} " ($start $width)))
          ($tail (format-args " {} 5" ($line)))
          ($rows (filter-atom (str:split "\n" (ct:read $map)) $row
                    (and (str:starts-with $row $head) (str:ends-with $row $tail)))))
     (ct:require (== (size-atom $rows) 1) (Origin $cc $needle $start $width $line 5 $rows))))

(= (names:compile $cc $kind $text)
   (let* (($dir (ct:file (format-args "{}-{}" ($cc $kind))))
          ($_dir (ct:mkdir $dir))
          ($unit (str:concat $dir "/unit.i"))
          ($object (str:concat $dir "/unit.o"))
          ($_save (ct:write $unit $text))
          ($_build (ct:run ($cc "-std=gnu11" "-O2" "-g0" "-c" $unit "-o" $object) 0)))
     ($object $unit)))

(= (names:preprocess $cc $source)
   (let* (($cesta (ct:cesta))
          ($map (ct:file "origins.txt"))
          (($native $_cc) (ct:run ($cc "-std=gnu11" "-E" "-P" $source) 0))
          (($text $_pp) (ct:run ($cesta "pp" "--cc" $cc "-std=gnu11" "-P" "--provenance" $map $source) 0))
          (($original $_i) (names:compile $cc "original" $native))
          (($expanded $unit) (names:compile $cc "expanded" $text))
          ($_same (ct:same-bytes $original $expanded))
          ($tree (ct:file "unit.csexp"))
          ($printed (ct:file "printed.i"))
          (($ast $_read) (ct:run ($cesta "read" $unit) 0))
          ($_wire (ct:write $tree $ast))
          (($result $_write) (ct:run ($cesta "write" $tree) 0))
          ($_save (ct:write $printed $result))
          (($again $_read2) (ct:run ($cesta "read" $printed) 0))
          ($_identity (ct:require (== $ast $again) ($cc "Unicode spelling changed on round trip"))))
     (names:origin $cc $source $text $map)))

(= (names:scopes $cc $source)
   (let* (($_native (ct:run ($cc "-std=c11" "-Wall" "-Wextra" "-Werror" "-fsyntax-only" $source) 0))
          ($dialect (str:concat "--dialect=" $cc)))
     (ct:run ((ct:cesta) "types" "--std=c11" $dialect $source) 0)))

(= (names:distinguish $cc $source)
   (let ($text $_err) (ct:run ((ct:cesta) "pp" "--cc" $cc "-std=c11" "-P" $source) 0)
     (ct:require (ct:contains $text "int n = 1 + 2;") (DistinctNames $cc $text))))

(= (names:main)
   (let* (($source (ct:file "unit.c"))
          ($compilers ("gcc" "clang"))
          ($_copy (ct:write $source (ct:read (ct:source "tests/pp/unicode-identifiers.c"))))
          ($_pp (map-atom $compilers $cc (names:preprocess $cc $source)))
          ; A typedef, a tag, a member, and a label with mixed spellings.
          ($_scopes (ct:write $source (str:join "" (
             "typedef int \\u03b1;\n"
             "struct \\u03b2 { α \\u03b3; };\n"
             "int f(α δ) { struct β v = { .γ = δ }; goto \\u03b5;\n"
             "ε: return v.γ; }\n"))))
          ($_typed (map-atom $compilers $cc (names:scopes $cc $source)))
          ; U+00E9 and U+0065 U+0301 are distinct C identifiers.
          ($_distinct (ct:write $source "#define é 1\n#define é 2\nint n = é + é;\n"))
          ($_both (map-atom $compilers $cc (names:distinguish $cc $source))))
     (Passed "Unicode identifiers preserve two objects, trees, byte origins, four C namespaces and distinct scalar sequences.")))

!(ct:begin "unicode-names")
!(ct:check (collapse (names:main)))
