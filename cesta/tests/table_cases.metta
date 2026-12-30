; Shared input and compiler checks for typed tables and their projections.
(= (table:fixture $relative)
   (ct:read (ct:source (str:concat "tests/tables/" $relative))))

(= (table:copy $dir $family $file)
   (fixture:save $dir $file (table:fixture (fixture:path $family $file))))

(= (table:need $where $text $fragments)
   (let $missing (filter-atom $fragments $part (not (ct:contains $text $part)))
     (ct:require (== $missing ()) (MissingFragments $where $missing $text))))

(= (table:run $arguments)
   (let ($out $_err) (ct:run (cons-atom (ct:cesta) $arguments) 0) $out))

(= (table:reject $arguments)
   (let ($_out $err) (ct:run (cons-atom (ct:cesta) $arguments) nonzero) $err))

(= (table:deny-header $dir $name $spec)
   (let* (($file (fixture:save $dir (str:concat $name ".export") $spec))
          ($out (fixture:path $dir (str:concat $name ".h")))
          ($_failed (table:reject ("export-header" $file "-o" $out))))
     (ct:require (not (fs:exists $out)) (RefusedHeaderWritten $out))))

(= (table:flags) ("-std=c11" "-Wall" "-Wextra" "-Werror" "-pedantic"))

(= (table:compile $dir $stem $cc $opts)
   (let* (($source (fixture:path $dir (str:concat $stem ".c")))
          ($exe (fixture:path $dir (format-args "{}-{}{}" ($stem $cc (str:join "" $opts)))))
          ($args (append (cons-atom $cc (table:flags)) $opts))
          ($_built (ct:run (append $args ("-I" $dir $source "-o" $exe)) 0))
          ($_ran (ct:run ($exe) 0)))
     (str:concat $cc (str:join "" $opts))))

(= (table:profile $dir $stem $cc)
   (map-atom ("-O0" "-O2") $opt (table:compile $dir $stem $cc ($opt))))

(= (table:builds $dir $stem)
   (let* (($gcc (table:profile $dir $stem "gcc"))
          ($clang (table:profile $dir $stem "clang"))
          ($runs (append $gcc $clang))
          ($_full (ct:require (== $runs ("gcc-O0" "gcc-O2" "clang-O0" "clang-O2"))
                              (MissingBuilds $stem $runs))))
     (JsonArray $runs)))
