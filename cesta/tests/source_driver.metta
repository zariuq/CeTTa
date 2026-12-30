; Use identical input names in independent directories so __FILE__,
; __BASE_FILE__ and __FILE_NAME__ are observable in both native objects.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")

(= (source:unit)
   (str:join "\n" (
      "#ifndef REENTERED"
      "/* Preserve columns, comments and source-line builtins. */"
      "#include \"local.h\""
      "#include \"empty.h\""
      "#include <limits.h>"
      "#define BUMP(x) ((x) + VALUE)"
      "#if ENABLED"
      "int f(void) { return BUMP(__LINE__); }"
      "#else"
      "int f(void) { return 0; }"
      "#endif"
      "const char *name = __FILE__;"
      "const char *base = __BASE_FILE__;"
      "const char *leaf = __FILE_NAME__;"
      "#define REENTERED"
      "#include \"unit.cesta\""
      "#else"
      "int self_included = 1;"
      "#endif" "")))

(= (source:value $text)
   (let ($prior $_rest) (str:split "int f(void) { return BUMP" $text)
     (+ (size-atom (str:split "\n" $prior)) 3)))

(= (source:setup $cc $kind $text)
   (let* (($path (fixture:dir (str:concat $cc $kind)))
          ($_local (fixture:save $path "local.h" "#define VALUE 3\n"))
          ($_empty (fixture:save $path "empty.h" "/* still a build dependency */\n"))
          ($_unit (fixture:save $path "unit.cesta" $text)))
     $path))

(= (source:flags $enabled)
   ("-std=gnu11" "-O2" "-g0" "-Wall" "-Wextra" "-Werror" (format-args "-DENABLED={}" ($enabled))))

(= (source:native $cc $enabled $args)
   (cons-atom $cc (append (source:flags $enabled) (append ("-x" "c") $args))))

(= (source:object $cc $native $doc)
   (let* (($args ("-c" "unit.cesta" "-o" "unit.o"))
          ($_ref (fixture:run $native (source:native $cc 1 $args)))
          ($_build (fixture:run $doc (fixture:cc $cc (source:flags 1) (append ("-MMD" "-MP") $args))))
          ($_bytes (ct:same-bytes (fixture:path $native "unit.o") (fixture:path $doc "unit.o")))
          ($dep (ct:read (fixture:path $doc "unit.d")))
          ($_inputs (map-atom ("unit.cesta" "local.h" "empty.h") $needed
                       (ct:require (ct:contains $dep $needed) (MissingDependency $cc $needed $dep)))))
     (map-atom ("limits.h" "cesta-generated") $unwanted
       (ct:require (not (ct:contains $dep $unwanted)) (LeakedDependency $cc $unwanted $dep)))))

(= (source:set $text)
   (sort-atom (unique-atom (str:split-whitespace $text))))

(= (source:dependencies $cc $native $doc $mode)
   (let* (($args ($mode "-MQ" "target space.o" "unit.cesta"))
          ($expected (fixture:run $native (source:native $cc 1 $args)))
          ($actual (fixture:run $doc (fixture:cc $cc (source:flags 1) $args)))
          ($joined (ct:replace $expected "\\\n" " ")))
     (ct:require (== (source:set $joined) (source:set $actual))
                 (ChangedDependencies $cc $mode $expected $actual))))

(= (source:preprocessing $cc $native $doc)
   (let* (($_deps (map-atom ("-M" "-MM") $mode (source:dependencies $cc $native $doc $mode)))
          ($args ("-E" "-P" "unit.cesta"))
          ($expected (fixture:run $native (source:native $cc 1 $args)))
          ($actual (fixture:run $doc (fixture:cc $cc (source:flags 1) $args))))
     (ct:require (== (str:split-whitespace $expected) (str:split-whitespace $actual))
                 (ChangedPreprocessing $cc $expected $actual))))

(= (source:links $cc $doc $value)
   (let* (($flags (source:flags 1))
          ($main (str:join "" ("extern int f(void); int main(void){ return f()==" (repr $value) "?0:1; }\n")))
          ($_main (fixture:save $doc "main.c" $main))
          ($_mixed (fixture:run $doc (fixture:cc $cc $flags ("main.c" "unit.cesta" "-o" "mixed"))))
          ($_first (fixture:run $doc ("./mixed")))
          ($_tiny (fixture:save $doc "tiny.cesta" "(unit (fn int extra () (return 2)))\n"))
          ($_other (ct:mkdir (fixture:path $doc "other")))
          ($_hdr (fixture:save $doc "other/local.h" "#define VALUE 17\n"))
          ($_src (fixture:save $doc "other/other.c" "#include \"local.h\"\nint other(void){return VALUE;}\n"))
          ($encoded (fixture:run $doc ((ct:cesta) "source" "other/other.c")))
          ($_wire (fixture:save $doc "other/other.cesta" $encoded))
          ($joined (str:join "" ("extern int f(void),extra(void),other(void);"
                                "int main(void){return f()==" (repr $value) "&&extra()==2&&other()==17?0:1;}\n")))
          ($_full (fixture:save $doc "joined.c" $joined))
          ($args ("joined.c" "unit.cesta" "tiny.cesta" "other/other.cesta" "-o" "joined"))
          ($_link (fixture:run $doc (fixture:cc $cc $flags $args))))
     (fixture:run $doc ("./joined"))))

; Start all four builds before any wait. Join every child before checking
; the statuses, so a failed sibling cannot remove another child's input.
(= (source:start $cc $dir $index)
   (let* (($active (% $index 2))
          ($name (format-args "parallel-{}.o" ($index)))
          ($command (fixture:cc $cc (source:flags $active) ("-c" "unit.cesta" "-o" $name)))
          ($owner (proc:spawn $command ((cwd $dir)))))
     ($owner $active $name)))

(= (source:join ($owner $active $name))
   (let* (($result (proc:await $owner)) ($_closed (proc:close $owner)))
     ($result $active $name)))

(= (source:reference $cc $native $doc ($result $active $name))
   (case $result
     (((proc:result (proc:exited 0) proc:normal $_out $_err
                   (proc:capture $n $n $m $m proc:eof proc:eof (proc:input $ic $ic)))
       (let* (($file (str:concat "reference-" $name))
              ($args ("-c" "unit.cesta" "-o" $file))
              ($_ref (fixture:run $native (source:native $cc $active $args))))
         (ct:same-bytes (fixture:path $doc $name) (fixture:path $native $file))))
      ($_ (ct:fail (ParallelBuild $cc $name $result))))))

(= (source:parallel $cc $native $doc)
   (let* (($all (map-atom (0 1 2 3) $i (source:start $cc $doc $i)))
          ($done (map-atom $all $job (source:join $job)))
          ($checked (map-atom $done $row (source:reference $cc $native $doc $row))))
     (ct:require (== $checked (true true true true)) (IncompleteBuilds $cc $checked))))

(= (source:mtime $dir $name)
   (let* (($info (fs:stat (fixture:path $dir $name) no-follow))
          ($_valid (ct:require (and (== (size-atom $info) 13) (== (car-atom $info) fs:stat))
                               (MissingTimestamp $name $info))))
     (index-atom $info 7)))

; Set the empty header's timestamp one second after the later output,
; retaining the nanosecond field so no sleep or clock granularity matters.
(= (source:later $dir)
   (let* (($latest (max (source:mtime $dir "unit.o") (source:mtime $dir "app")))
          ($ns (repr (+ $latest 1000000000)))
          ($end (str:byte-length $ns))
          ($dot (- $end 9))
          ($stamp (str:join "" ("@" (str:byte-slice $ns 0 $dot) "." (str:byte-slice $ns $dot $end))))
          ($_touch (fixture:run $dir ("touch" "-d" $stamp "empty.h"))))
     (ct:require (> (source:mtime $dir "empty.h") $latest) (HeaderTimestamp $stamp))))

(= (source:incremental $cc $dir)
   (let* (($text (str:join "" (
              ".DEFAULT_GOAL := app\nCFLAGS := " (str:join " " (source:flags 1)) " -MMD -MP\n"
              "include " (ct:source "cesta.mk") "\n"
              "app: main.o unit.o\n\t$(CC) $^ -o $@\n-include main.d unit.d\n")))
          ($_file (fixture:save $dir "Makefile" $text))
          ($make ("make" "-s" (str:concat "CC=" $cc) (str:concat "CESTA=" (ct:cesta))))
          ($_initial (fixture:run $dir $make))
          ($_run (fixture:run $dir ("./app")))
          ($before (source:mtime $dir "unit.o"))
          ($_unchanged (fixture:run $dir $make))
          ($_stable (ct:require (== (source:mtime $dir "unit.o") $before) (UnnecessaryRebuild $cc)))
          ($_modified (source:later $dir))
          ($_updated (fixture:run $dir $make)))
     (ct:require (not (== (source:mtime $dir "unit.o") $before)) (MissingInvalidation $cc))))

(= (source:compiler $cc $text $value)
   (let* (($native (source:setup $cc "-native" $text))
          ($doc (source:setup $cc "-document" $text))
          ($encoded (fixture:run $native ((ct:cesta) "source" "unit.cesta")))
          ($_source (fixture:save $doc "unit.cesta" $encoded))
          ($bytes (fixture:run $doc ((ct:cesta) "source-bytes" "unit.cesta")))
          ($_original (ct:require (== $bytes $text) (SourceRoundTrip $cc)))
          ($_objects (source:object $cc $native $doc))
          ($_pp (source:preprocessing $cc $native $doc))
          ($_link (source:links $cc $doc $value))
          ($_parallel (source:parallel $cc $native $doc))
          ($_bad (fixture:save $doc "invalid.cesta" "(cesta source/10 \"int injected;\")\n"))
          ($_refused (fixture:refuse $doc ((ct:cesta) "cc" "--cc" $cc "-c" "invalid.cesta") "source/1")))
     (source:incremental $cc $doc)))

(= (source:main)
   (let* (($text (source:unit))
          ($value (source:value $text))
          ($runs (map-atom ("gcc" "clang") $cc (source:compiler $cc $text $value)))
          ($_both (ct:require (== $runs (true true)) (MissingCompiler $runs))))
     (Passed "Both source drivers preserved native objects, dependencies, mixed links, concurrent configurations and incremental builds.")))

!(ct:begin "source-driver")
!(ct:check (collapse (source:main)))
