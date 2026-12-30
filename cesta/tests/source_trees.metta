; C's source tree must account for every byte, including comments,
; ill-formed text inside inactive branches and input outside tokens.
; --core-only uses just this checkout's fixtures.
!(import! &self "cesta_test.metta")

(= (trees:structures)
   (("comments.c" "gnu11" ("DefineObject"))
    ("comments.c" "c11" ("DefineObject"))
    ("trigraphs.c" "c11" ("DefineObject"))
    ("trigraphs.c" "gnu11" ("TextLine"))
    ("digraphs.c" "gnu11" ("DefineObject" "IfSection" "EndifLine"))
    ("raw-strings.c" "gnu11" ("PPRawString"))
    ("raw-strings.c" "c11" ("PPUnterminated"))
    ("quotes.c" "gnu11" ("PPUnterminated" "PPCharacter"))
    ("header-names.c" "gnu11" ("PPHeaderName" "Include"))
    ("lenient-directives.c" "gnu11" ("LenientDefine" "LenientIfDefined" "LenientEndif"
                                    "LenientInclude" "LenientUndef" "LenientElse"))
    ("gnu-directives.c" "gnu11" ("Ident" "Sccs" "Warning" "ElifDefined" "ElifNotDefined"
                                "LineMarker" "NullDirective" "NonDirectivePart" "Assert"
                                "Import" "IncludeNext" "Embed"))
    ("defines.c" "gnu11" ("DefineObject" "DefineFunction" "DefineVariadic" "DefineVariadicList"
                         "DefineNamedVariadic" "NoIdentifiers" "Undef"))
    ("standard-examples.c" "gnu11" ("DefineFunction" "Undef" "TextLine"))))

(= (trees:refusals)
   (("unterminated-comment.c" "unterminated comment")
    ("endif-without-if.c" "#endif without #if")
    ("unterminated-if.c" "unterminated #if")
    ("else-after-else.c" "#else after #else")
    ("elif-after-else.c" "#elif after #else")
    ("unterminated-raw-string.c" "unterminated raw string literal")))

(= (trees:malformed)
   ("(cesta source/10 \"int x;\")"
    "(cesta source/1x \"int x;\")"
    "(cesta source/1 \"int x;\") \"int injected;\""
    "(cesta source/1 \"int x;\") (cesta source/1 \"int injected;\")"
    "(cesta source/1 \"int x;\""
    "(cesta source/1 \"int x;\"))"))

(= (trees:decoder)
   (let* (($file (ct:file "source.cesta"))
          ($request ((ct:cesta) "source-bytes" $file))
          ($_bad (map-atom (trees:malformed) $input
                  (let* (($_write (ct:write $file $input))
                         (($out $_error) (ct:run $request nonzero)))
                     (ct:require (== $out "") (LeakedBytes $input $out)))))
          ($_write (ct:write $file "(cesta source/1 \"int x;\") ; trailing document comment\n"))
          (($bytes $_err) (ct:run $request 0)))
     (ct:require (== $bytes "int x;") (TrailingComment $bytes))))

(= (trees:regular $path $hint)
   (or (== $hint regular)
       (if (== $hint directory) false
           (case (fs:metadata $path follow) (((fs:info regular $_s $_id) true) ($_ false))))))

(= (trees:walk $owner $core $items)
   (case (fs:walk-next $owner no-follow ())
     (((fs:end $_count) $items)
      ((fs:walk-entry $path $rel $name $hint $_index)
       (let* (($c (str:ends-with $name ".c"))
              ($take (if $core (and $c (== $rel $name)) (or $c (str:ends-with $name ".h"))))
              ($keep (if $take (trees:regular $path $hint) false))
              ($item (if $core $name $path)))
         (trees:walk $owner $core (if $keep (cons-atom $item $items) $items))))
      ($err (ct:fail (SourceWalk $err))))))

(= (trees:files $path $core)
   (if (fs:exists $path)
       (let* (($owner (fs:walk-open $path))
              ($found (trees:walk $owner $core ()))
              ($_closed (fs:close $owner)))
         (sort-atom $found))
       ()))

(= (trees:preprocess $path $mode $status)
   (let $standard (str:concat "-std=" $mode)
     (map-atom ("gcc" "clang") $cc (ct:run ($cc $standard "-E" "-P" $path) $status))))

(= (trees:required $name $mode $text)
   (let $requests (filter-atom (trees:structures) ($file $dialect $_)
                    (and (== $name $file) (== $mode $dialect)))
     (map-atom $requests ($_case $_language $constructors)
       (map-atom $constructors $ctor
          (let $key (str:concat "(c:" $ctor)
            (ct:require (or (ct:contains $text (str:concat $key " "))
                            (ct:contains $text (str:concat $key ")")))
                        (ExpectedConstructor $name $mode $ctor)))))))

(= (trees:core $name $mode)
   (let* (($path (ct:source (str:concat "tests/source/" $name)))
          ($standard (str:concat "--std=" $mode))
          ($_reference (trees:preprocess $path $mode 0))
          ($_exact (ct:run ((ct:cesta) "source" $standard "--check" $path) 0))
          (($wire $_err) (ct:run ((ct:cesta) "source" $standard $path) 0)))
     (trees:required $name $mode $wire)))

(= (trees:negative ($name $why))
   (let* (($file (ct:source (str:concat "tests/source/refused/" $name)))
          ($_reference (trees:preprocess $file "gnu11" nonzero)))
     (ct:refuse ((ct:cesta) "source" "--std=gnu11" "--check" $file) $why)))

(= (trees:corpus)
   (let* (($embedded (fs:exists (ct:source "../native/gslt/build.mk")))
          ($root (ct:source (if $embedded "../../.." "..")))
          ($workspace (system:getenv-or-default "CESTA_WORKSPACE" $root))
          ($external (system:getenv-or-default "CESTA_CETTA_CORPUS" ""))
          ($checkout (if (== $external "") (str:concat $workspace "/hyperon/CeTTa") $external))
          ($swi (system:getenv-or-default "CESTA_SWI_SOURCE" (str:concat $workspace "/repos/swipl-devel/src")))
          ; CeTTa's runtime/ holds local build products. Read all three
          ; source trees in an integrated checkout. External corpora keep
          ; their original src/ and runtime/ directory layout.
          ($dirs (if (and $embedded (== $external ""))
                     ((ct:source "../src") (ct:source "../native") (ct:source "src") $swi)
                     ((str:concat $checkout "/src") (str:concat $checkout "/runtime") $swi)))
          ($paths (foldl-atom $dirs () $files $dir (append $files (trees:files $dir false))))
          ($_present (ct:require (> (size-atom $paths) 0) "no source corpus found")))
     (sort-atom $paths)))

(= (trees:count $path $row ($a $b $c))
   (let* (($prefix (str:concat $path ": "))
          ($_name (ct:require (str:starts-with $row $prefix) (WrongSourceRow $path $row)))
          ($tail (str:byte-slice $row (str:byte-length $prefix) (str:byte-length $row)))
          (($lines "lines," $tokens "tokens," $directives "directives;" "exact") (str:split " " $tail)))
     ((+ $a (str:string->number $lines))
      (+ $b (str:string->number $tokens))
      (+ $c (str:string->number $directives)))))

(= (trees:batch $files $mode $totals)
   (let* (($cmd ((ct:cesta) "source" (str:concat "--std=" $mode) "--check"))
          (($out $_error) (ct:run (append $cmd $files) 0))
          ($rows (filter-atom (str:split "\n" $out) $row (not (== $row ""))))
          ($n (size-atom $files))
          ($_all (ct:require (== (size-atom $rows) $n) (MissingSourceRows $mode $files))))
     (foldl-atom (list:range $n) $totals $total $i
       (trees:count (index-atom $files $i) (index-atom $rows $i) $total))))

(= (trees:check $paths $mode $from $totals)
   (let $n (size-atom $paths)
     (if (>= $from $n) $totals
       (let* (($next (if (> (+ $from 64) $n) $n (+ $from 64)))
              ($files (map-atom (list:range $from $next) $i (index-atom $paths $i)))
              ($all (trees:batch $files $mode $totals)))
         (trees:check $paths $mode $next $all)))))

(= (trees:external)
   (let* (($paths (trees:corpus))
          (($lines $tokens $directives) (trees:check $paths "gnu11" 0 (0 0 0)))
          ($_c11 (trees:check $paths "c11" 0 (0 0 0))))
     (format-args "{} corpus files exact in both dialects ({} lines, {} tokens, {} directives). "
                  ((size-atom $paths) $lines $tokens $directives))))

(= (trees:main)
   (let* (($options (map-atom (cdr-atom (system:args)) $arg (str:concat $arg "")))
          ($_args (ct:require (or (== $options ()) (== $options ("--core-only"))) (InvalidOptions $options)))
          ($_decoder (trees:decoder))
          ($cases (trees:files (ct:source "tests/source") true))
          ($_required (map-atom (trees:structures) ($name $_mode $_heads)
                        (ct:require (ct:member $name $cases) (MissingSource $name))))
          ($_positive (map-atom $cases $name
                        (map-atom ("gnu11" "c11") $mode (trees:core $name $mode))))
          ($_refused (map-atom (trees:refusals) $p (trees:negative $p)))
          ($prefix (if (== $options ()) (trees:external) "")))
     (Passed (format-args "{}{} source cases exact in both dialects, {} shared compiler refusals and {} malformed documents."
                         ($prefix (size-atom $cases) (size-atom (trees:refusals)) (size-atom (trees:malformed)))))))

!(ct:begin "source-trees")
!(ct:check (collapse (trees:main)))
