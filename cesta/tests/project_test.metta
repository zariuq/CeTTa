; The checked header, its implementation and its client are shared
; between project, separate compilation and ownership tests.
!(import! &self "native_cases.metta")
!(import! &self "diagnostic_test.metta")

(= (project:reader $file)
   (ct:read (ct:source (str:concat "tests/reader/" $file))))

(= (project:unit $body $owns $header)
   (str:join "\n"
      ("(cesta native-c/1 compact-c/2" "  (unit"
       (str:join "" ("    (ownership (check-all)" $owns ")"))
       (format-args "    (include {})" ((json:stringify $header)))
       (format-args "    (native {})))" ((json:stringify $body))) "")))

(= (project:checked $body) (project:unit $body "" "reader.h"))

(= (project:create $name $files $targets)
   (let* (($dir (fixture:dir $name))
          ($_include (ct:mkdir (fixture:path $dir "include")))
          ($_src (ct:mkdir (fixture:path $dir "src")))
          ($_inputs (map-atom $files ($file $text) (fixture:save $dir $file $text)))
          ($_description (fixture:save $dir "cesta.project"
             (str:join "\n" ("(cesta project/1 (out \"out\")"
                 "  (profile hosted (flags \"-std=c11\" \"-Wall\" \"-Werror\"))"
                 $targets ")" "")))))
     $dir))

(= (project:result $dir $args $ok)
   (let* (($argv (cons-atom (ct:cesta) $args))
          (($out $_error) (ct:run-options $argv ((cwd $dir)) (if $ok 0 nonzero)))
          ($doc (diag:object $out))
          ($_ok (diag:fields $doc (("ok" $ok)))))
     $doc))

(= (project:array $doc $key)
   (case (diag:field $doc $key)
     (((JsonArray $items) $items)
      ($_ (ct:fail (MissingArray $key $doc))))))

(= (project:named $doc $key $name)
   (case (filter-atom (project:array $doc $key) $entry (== (diag:field $entry "name") $name))
     ((($entry) $entry)
      ($other (ct:fail (ExpectedOneEntry $key $name $other))))))

; The implementation allows a null result. The public header promises a
; non-null pointer. Each unit alone is well formed.
(= (project:mismatch $command)
   (let* (($header (project:reader "reader.h"))
          ($decl (ct:replace (project:reader "reader.h.ownership") " nullable))" "))"))
          ($owns (str:join "\n" ("" "(record Reader (field bytes (borrow read)))"
                     "(function reader_peek (returns-borrow 0 bytes nullable))"
                     "(function reader_position (returns-borrow 0 at))" "(function reader_step)"
                     "(unchecked fence (obligation \"An empty instruction sequence.\"))")))
          ($dir (project:create "mismatch"
                  (("include/reader.h" $header) ("include/reader.h.ownership" $decl)
                   ("include/reader_impl.h" (ct:replace $header "READER_H" "READER_IMPL_H"))
                   ("src/reader.cesta" (project:unit (project:reader "reader.inc") $owns "reader_impl.h"))
                   ("src/client.cesta" (project:checked (project:reader "client.inc"))))
                  "(target app (profile hosted) (sources \"src/*.cesta\") (include \"include\"))"))
          ($failure (project:result $dir ($command "--cc" "gcc" "--json") false))
          ($mismatches (filter-atom (project:array $failure "diagnostics") $d
             (and (== (json:get $d "kind") "link-contract-mismatch")
                  (== (json:get $d "symbol") "reader_peek")))))
      (ct:require (> (size-atom $mismatches) 0) (MissedLinkMismatch $command $failure))))
