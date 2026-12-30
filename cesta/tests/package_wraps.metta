; Use the packages as clients do. Their own build and link flags come
; from the project declarations shared with the original regression tests.
!(import! &self "cesta_test.metta")
!(import! &self "project_test.metta")

(= (wrap:setup $name)
   (let* (($dir (fixture:dir $name))
          ($pkg (ct:source (str:concat "packages/" $name)))
          ($files (ct:source (str:concat "tests/wraps/" $name)))
          ($_packages (ct:mkdir (fixture:path $dir "packages")))
          ($_copy (fixture:run $dir ("cp" "-R" $pkg "packages")))
          ($_src (ct:mkdir (fixture:path $dir "src")))
          ($_main (fixture:save $dir "src/main.c" (ct:read (fixture:path $files "main.c"))))
          ($_check (fixture:save $dir "src/main.c.ownership" "(cesta ownership-unit/1\n  (check-all))\n"))
          ($_project (fixture:save $dir "cesta.project" (ct:read (fixture:path $files "cesta.project")))))
     $dir))

(= (wrap:client $name $calls)
   (let* (($dir (wrap:setup $name))
          ($_lock (fixture:run $dir ((ct:cesta) "lock" "--cc" "gcc")))
          ($_check (project:result $dir ("check" "--cc" "gcc" "--json") true))
          ($_runs (map-atom ("gcc" "clang") $cc
                   (let $_ (fixture:run $dir ((ct:cesta) "build" "--cc" $cc))
                     (ct:run ((fixture:path $dir "out/app/app")) 0))))
          ($audit (project:result $dir ("audit" "--cc" "gcc" "--json") true))
          (($package) (project:array $audit "packages"))
          ($_name (diag:fields $package (("name" $name))))
          (($target) (project:array $audit "targets")))
     (map-atom $calls $symbol (project:named $target "foreign" $symbol))))

(= (wrap:refusal $package ($test $kind))
   (let* (($path (format-args "tests/wraps/{}/{}.c" ($package $test)))
          ($source (fixture:save (ct:work) (str:concat $test ".c") (ct:read (ct:source $path))))
          ($_contract (ct:write (str:concat $source ".ownership") "(cesta ownership-unit/1 (check-all))\n"))
          ($include (ct:source (str:concat "packages/" $package)))
          (($_out $err) (ct:run ((ct:cesta) "cc" "--json-diagnostics" "--cc" "gcc"
                                   "-std=c11" "-I" $include "-fsyntax-only" $source) nonzero))
          ($first (diag:object (car-atom (str:split "\n" $err))))
          ($_severity (diag:fields $first (("severity" "error")))))
     (if (== $kind any) true (diag:fields $first (("kind" $kind))))))

(= (wrap:posix)
   (let $_ (wrap:client "posix" ("cesta_posix_open_temp" "cesta_posix_write" "cesta_posix_read"
                                 "cesta_posix_rewind" "cesta_posix_close"))
      (map-atom (("fd_leak" any) ("double_close" "use-after-move") ("use_after_close" "use-after-move")
                 ("inspect_capability" any) ("oob_view" any))
         $case (wrap:refusal "posix" $case))))

(= (wrap:zlib)
   (let $_ (wrap:client "zlib" ("cesta_deflater_new" "cesta_deflater_finish" "cesta_deflater_free"
                                "cesta_inflater_new" "cesta_inflater_finish" "cesta_inflater_free"))
      (map-atom (("alias_src_dst" "loan-conflict") ("stream_leak" any) ("double_free" "use-after-move"))
         $case (wrap:refusal "zlib" $case))))

(= (wrap:available)
   (let* (($src "#include <zlib.h>\nint main(void) { return zlibVersion() == 0; }\n")
          (($rc $_out $_err) (ct:status ("gcc" "-x" "c" "-" "-lz" "-o" (ct:file "zlib-probe"))
                                        ((stdin $src)))))
     (== $rc 0)))

(= (wrap:main)
   (let* (($_begin (ct:begin "package-wraps"))
          ($_posix (wrap:posix)))
     (if (or (ct:member --skip-zlib (system:args)) (not (wrap:available)))
         (Passed "POSIX file operations and five refusals. SKIP zlib.")
         (let $_ (wrap:zlib) (Passed "POSIX file operations, zlib round trip, package audits and eight refusals.")))))
!(ct:check (collapse (wrap:main)))
