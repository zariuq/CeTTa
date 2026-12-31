; Shared data and observations for mixed C and Cesta projects.
(= (fixture:dir $cc)
   (let* (($path (ct:file $cc)) ($_created (ct:mkdir $path))) $path))
(= (fixture:path $dir $name) (format-args "{}/{}" ($dir $name)))
(= (fixture:save $dir $name $text)
   (let* (($path (fixture:path $dir $name)) ($_saved (ct:write $path $text))) $path))

(= (fixture:run $dir $argv)
   (let ($out $_err) (ct:run-options $argv ((cwd $dir)) 0) $out))

(= (fixture:cc $cc $flags $args)
   (let $tool (ct:cesta)
     (append ($tool "cc" "--cc" $cc) (append $flags $args))))

(= (fixture:compile-run $dir $cc $flags $source $name)
   (let* (($exe (fixture:path $dir $name))
          ($_built (fixture:run $dir (fixture:cc $cc $flags ($source "-o" $exe)))))
     (fixture:run $dir ($exe))))

(= (fixture:refuse $dir $argv $marker)
   (let ($_out $err) (ct:run-options $argv ((cwd $dir)) nonzero)
     (if (ct:contains $err $marker) $err (ct:fail (MissingDiagnostic $argv $marker $err)))))

(= (fixture:document $forms)
   (str:join "" ("(cesta native-c/1 compact-c/2 (unit " $forms "))\n")))

(= (fixture:use $module $theory)
   (format-args "(use-macros {} {}) " ((json:stringify $module) $theory)))

(= (fixture:summary $dir $records $extra)
   (let* (($digest (ct:sha256 (ct:cesta)))
          ($pairs (append ((JsonPair "records" (JsonArray $records))) $extra))
          ($all (append $pairs ((JsonPair "binary_sha256" $digest)))))
     (ct:summary (str:concat $dir "/summary.json") (JsonObject $all))))
