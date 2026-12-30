; Object identity is tested against a separate handwritten translation
; unit, then the actual Cesta object is linked and executed.
(= (library:flags $opt) ("-std=gnu11" $opt "-g0" "-Wall" "-Wextra" "-Werror"))

(= (library:compare $cc $dir $source $manual $stem $flags)
   (let* (($obj (fixture:path $dir (str:concat $stem ".o")))
          ($ref (fixture:path $manual (format-args "{}{}.o" ($cc $stem))))
          ($exe (fixture:path $dir (str:concat $stem "-program")))
          ($_actual (fixture:run $dir (fixture:cc $cc $flags ("-c" $source "-o" $obj))))
          ($_expected (fixture:run $manual (append (cons-atom $cc $flags) ("-c" "program.c" "-o" $ref))))
          ($_same (ct:same-bytes $obj $ref))
          ($_linked (fixture:run $dir ($cc $obj "-o" $exe)))
          ($_checked (fixture:run $dir ($exe))))
     (ct:sha256 $obj)))

(= (library:objects $cc $dir $source $manual)
   (map-atom ("-O0" "-O2") $opt
     (let $hash (library:compare $cc $dir $source $manual $opt (library:flags $opt))
       (JsonObject ((JsonPair "optimization" $opt) (JsonPair "sha256" $hash))))))

(= (library:expanded $cc $dir $source)
   (let* (($tool (ct:cesta))
          ($expanded (fixture:run $dir ($tool "expand" "--cc" $cc $source))))
     (fixture:save $dir "exported.c" $expanded)))

(= (library:export-run $cc $dir $plain $name $extra)
   (let* (($args (append ($cc "-std=gnu11" "-O2" "-Wall" "-Wextra" "-Werror") $extra))
          ($exe (fixture:path $dir $name))
          ($_compiled (fixture:run $dir (append $args ($plain "-o" $exe)))))
     (fixture:run $dir ($exe))))

(= (library:reject $dir $cc $name $source $extra $markers)
   (let* (($obj (fixture:path $dir (str:concat $name ".o")))
          ($flags (cons-atom "-std=gnu11" $extra))
          ($cmd (fixture:cc $cc $flags ("-c" $source "-o" $obj)))
          (($_out $err) (ct:run-options $cmd ((cwd $dir)) nonzero))
          ($hits (filter-atom $markers $word (ct:contains $err $word))))
     (ct:require (> (size-atom $hits) 0) (WrongDiagnostic $cc $name $err))))

(= (library:summary $dir $rows $module)
   (let* (($hash (ct:sha256 $module))
          ($_both (ct:require (== (size-atom $rows) 2) (MissingCompilers $dir))))
     (fixture:summary $dir $rows ((JsonPair "module_sha256" $hash)))))
