; Source diagnostics, DWARF locations, debugger breakpoints and C's
; __FILE__/__LINE__ must all name the same authored Cesta program.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "presentation_cases.metta")

(= (one:document $forms)
   (str:join "" ("(cesta native-c/1 compact-c/2\n  (unit\n"
                 (str:join "" (map-atom $forms $form (format-args "    {}\n" ($form)))) "  ))\n")))

(= (one:compile $dir $cc $args $code)
   (let ($_result $err) (ct:run-options (fixture:cc $cc () $args) ((cwd $dir)) $code) $err))

(= (one:words $line $needles)
   (== (filter-atom $needles $word (not (ct:contains $line $word))) ()))

(= (one:located $fields)
   (if (< (size-atom $fields) 5) false
     (let* (($row (index-atom $fields 1))
            ($column (index-atom $fields 2))
            ($kind (str:trim (index-atom $fields 3))))
       (and (and (not (== $row "")) (not (== $column "")))
         (and (and (str:is-all-in digit $row) (str:is-all-in digit $column))
              (or (or (== $kind "error") (== $kind "warning"))
                  (or (== $kind "note") (== $kind "fatal error"))))))))

(= (one:findings $lines)
   (let $indices (filter-atom (list:range (size-atom $lines)) $i
                   (one:located (str:split ":" (index-atom $lines $i))))
     (map-atom $indices $i
       (let* (($text (index-atom $lines $i))
              ($fields (str:split ":" $text))
              ($path (car-atom $fields))
              ($row (str:string->number (index-atom $fields 1)))
              ($column (str:string->number (index-atom $fields 2)))
              ($kind (str:trim (index-atom $fields 3)))
              ($message (str:join ":" (cdr-atom (cdr-atom (cdr-atom (cdr-atom $fields)))))))
         ($path $row $column $kind $message $i)))))

(= (one:matches $path $kind $needles ($file $_row $_col $level $message $_index))
   (and (and (== $file $path) (== $kind $level)) (one:words $message $needles)))

; Check the line and caret as printed, independently of the coordinates
; in the diagnostic header. The first column is one, including indentation.
(= (one:excerpt $lines $text ($file $row $column $_level $_message $i))
   (let* (($source (index-atom $lines (+ $i 1)))
          ($arrow (index-atom $lines (+ $i 2)))
          (($line $shown) (str:split "| " $source))
          (($margin $caret) (str:split "| " $arrow))
          ($expected (index-atom (str:split "\n" $text) (- $row 1)))
          ($x (+ 1 (str:find-index "^" $caret)))
          ($_line (front:exact ($file Row) (str:trim $line) (str:number->string $row)))
          ($_source (front:exact ($file Excerpt) $shown $expected))
          ($_margin (front:exact ($file Margin) (str:trim $margin) "")))
     (ct:require (and (== $x $column) (> $x 0)) (WrongCaret $file $column $arrow))))

(= (one:check $path $text $err $line $columns $kind $needles)
   (let* (($lines (str:split "\n" $err))
          ($found (one:findings $lines))
          ($matches (filter-atom $found $entry (one:matches $path $kind $needles $entry)))
          ($_found (ct:require (> (size-atom $matches) 0) (MissingDiagnostic $path $kind $err)))
          ($first (car-atom $matches))
          ($row (index-atom $first 1))
          ($column (index-atom $first 2))
          ($hits (filter-atom $columns $allowed (== $allowed $column)))
          ($_exact (ct:require (and (== $row $line) (> (size-atom $hits) 0))
                              (WrongPosition $path $line $columns $first))))
     (one:excerpt $lines $text $first)))

(= (one:column $text $line $marker)
   (let* (($row (index-atom (str:split "\n" $text) (- $line 1)))
          ($position (str:find-index $marker $row))
          ($_found (ct:require (>= $position 0) (MissingSourceText $line $marker))))
     (+ $position 1)))

(= (one:bad-call $dir $cc $file $text $flags $line $declaration)
   (let* (($_saved (fixture:save $dir $file $text))
          ($args (append $flags ("-c" $file "-o" "bad.o")))
          ($err (one:compile $dir $cc $args nonzero))
          ($columns ((one:column $text $line "add 1") (one:column $text $line "(call add")))
          ($note (one:column $text $declaration "add"))
          ($_error (one:check $file $text $err $line $columns "error" ("argument")))
          ($_declared (one:check $file $text $err $declaration ($note) "note" ("declared"))))
     (ct:require (not (or (ct:contains $err "cesta-generated") (ct:contains $err ".c:")))
                 (LeakedCName $err))))

(= (one:bad-inputs $dir $cc)
   (let* (($bad (one:document
                  ("(include <stdio.h>)" "(fn int add ((int a) (int b)) (return (+ a b)))" "(fn int main (void)"
                   "  (var int x (call add 1))" "  (call printf \"%d\\n\" x)" "  (return 0))")))
          ($_call (one:bad-call $dir $cc "bad.cesta" $bad () 6 4))
          ($ast "(unit\n  (fn int add ((int a) (int b)) (return (+ a b)))\n  (fn int main (void)\n    (var int x (call add 1))\n    (return x)))\n")
          ($_ast (one:bad-call $dir $cc "ast.cesta" $ast ("-std=gnu11") 4 2))
          ($warn (one:document ("(fn int main (void)" "  (var int unused 1)" "  (return 0))")))
          ($_warn (fixture:save $dir "warn.cesta" $warn))
          ($warning (one:compile $dir $cc ("-Wall" "-c" "warn.cesta" "-o" "warn.o") 0))
          ($columns (map-atom (list:range 39) $i (+ $i 1)))
          ($_warning (one:check "warn.cesta" $warn $warning 4 $columns "warning" ("unused")))
          ($wrong (one:document ("(fn int main" "  (frobnicate 1 2)" "  (return 0))")))
          ($_wrong (fixture:save $dir "wrong.cesta" $wrong))
          ($broken (one:compile $dir $cc ("-c" "wrong.cesta" "-o" "wrong.o") nonzero))
          ($lines (str:split "\n" $broken))
          ($found (one:findings $lines))
          ($_some (ct:require (> (size-atom $found) 0) (MissingFrontendDiagnostic $broken)))
          ($first (car-atom $found))
          ($_location (ct:require (one:matches "wrong.cesta" "error" () $first) (WrongSource $broken))))
     (one:excerpt $lines $wrong $first)))

(= (one:included $dir $cc)
   (let* (($_header (fixture:save $dir "broken.h" "int broken(void) { return }\n"))
          ($_caller (fixture:save $dir "header.cesta" (one:document
                        ("(include \"broken.h\")" "(fn int main (void) (return 0))"))))
          ($errors (one:compile $dir $cc ("-c" "header.cesta" "-o" "header.o") nonzero))
          ($_both (front:markers include $errors ("header.cesta:3" "broken.h:1")))
          ($_clean (ct:require (not (ct:contains $errors "cesta-generated")) (GeneratedHeader $errors)))
          ($_other (fixture:save $dir "second.cesta" (one:document ("(fn int second (void) (return missing))"))))
          ($link (one:compile $dir $cc ("bad.cesta" "second.cesta" "-o" "both") nonzero))
          ($rows (one:findings (str:split "\n" $link)))
          ($bad (filter-atom $rows $row (== (index-atom $row 3) "error")))
          ($names (map-atom $bad $row (car-atom $row))))
     (ct:require (and (and (> (size-atom (filter-atom $names $x (== $x "bad.cesta"))) 0)
                           (> (size-atom (filter-atom $names $y (== $y "second.cesta"))) 0))
                      (== (filter-atom $names $file
                           (not (or (== $file "bad.cesta") (== $file "second.cesta")))) ()))
                 (WrongLinkDiagnostics $link))))

(= (one:decoded-row $fields)
   (if (< (size-atom $fields) 3) false
       (and (str:is-all-in digit (index-atom $fields 1)) (str:starts-with (index-atom $fields 2) "0x"))))

(= (one:dwarf $dir $good)
   (let* (($text (fixture:run $dir ("objdump" "--dwarf=decodedline" "./good")))
          ($lines (str:split "\n" $text))
          ($tokens (map-atom $lines $line (str:split-whitespace $line)))
          ($rows (filter-atom $tokens $row (one:decoded-row $row)))
          ($authored (filter-atom $rows $row (== (car-atom $row) "good.cesta")))
          ($foreign (filter-atom $rows $row (str:ends-with (car-atom $row) ".c")))
          ($height (front:occurrences $good "\n"))
          ($numbers (map-atom $authored $row (str:string->number (index-atom $row 1))))
          ($outside (filter-atom $numbers $n (or (< $n 1) (> $n $height))))
          ($_rows (ct:require (and (> (size-atom $authored) 0) (and (== $foreign ()) (== $outside ())))
                              (BadDebugRows $text))))
     (size-atom $authored)))

(= (one:gdb $dir)
   (let* (($cmd ("gdb" "-q" "-batch" "-ex" "break good.cesta:9" "-ex" "run" "-ex" "info line" "./good"))
          ($session (fixture:run $dir $cmd))
          ($wanted ("good.cesta:9" "good.cesta, line 9" "Line 9 of \"good.cesta\""))
          ($hits (filter-atom $wanted $part (ct:contains $session $part))))
     (ct:require (> (size-atom $hits) 0) (MissingBreakpoint $session))))

(= (one:assertion $dir)
   (case (proc:run ("./good" "x") ((cwd $dir)))
     (((proc:result (proc:signaled 6) proc:normal $_out $err
                    (proc:capture $n $n $m $m proc:eof proc:eof (proc:input $ic $ic)))
       (front:markers assertion $err ("good.cesta:8")))
      ($bad (ct:fail (MissingAssertion $bad))))))

(= (one:good $dir $cc)
   (let* (($good (one:document
                   ("(include <stdio.h>)" "(include <assert.h>)"
                    "(fn int add ((int a) (int b)) (return (+ a b)))"
                    "(fn int main ((int argc) (char (** argv)))"
                    "  (call printf \"%s %d\\n\" __FILE__ __LINE__)"
                    "  (call assert (< argc 2))"
                    "  (return (- (call add 1 2) 3)))")))
          ($_source (fixture:save $dir "good.cesta" $good))
          ($_built (one:compile $dir $cc ("-g" "-O0" "good.cesta" "-o" "good") 0))
          ($out (fixture:run $dir ("./good")))
          ($_line (front:exact ($cc SourceMacro) $out "good.cesta 7\n"))
          ($_assertion (one:assertion $dir))
          ($count (one:dwarf $dir $good))
          ($_debug (one:gdb $dir))
          ($_default (one:compile $dir $cc ("-c" "good.cesta") 0))
          ($_name (ct:require (fs:exists (fixture:path $dir "good.o")) (MissingObject $cc)))
          ($tool (ct:cesta))
          ($export (fixture:path $dir "good.export.c"))
          ($_exported (fixture:run $dir ($tool "export-c" "-o" $export "good.cesta" "--")))
          ($_plain (ct:require (not (ct:contains (ct:read $export) "#line")) (LineDirective $export)))
          ($cpp (fixture:run $dir (fixture:cc $cc () ("-E" "good.cesta"))))
          ($_cpp (front:markers Preprocessor $cpp ("\"good.cesta\"")))
          ($nested (front:child $dir "out"))
          ($_other (one:compile $dir $cc ("-c" "good.cesta" "-o" "out/good.o") 0))
          ($cache (fs:metadata (fixture:path $nested ".cesta-generated") no-follow))
          ($_cache (case $cache (((fs:info directory $_size $_id) true)
                                 ($_ (ct:fail (UnexpectedCache $cache))))))
          ($_root (ct:require (not (fs:exists (fixture:path $dir "build"))) (LeakedBuild $cc))))
     $count))

(= (one:branch $dir $cc)
   (let* (($branch (one:document
                     ("(fn int main (void)" "  (cpp-if \"1\"" "    (then"
                      "      (var int y 0)" "      (return (call undefined_function y)))"
                      "    (else (return 0))))")))
          ($_source (fixture:save $dir "branch.cesta" $branch))
          ($err (one:compile $dir $cc ("-std=c11" "-c" "branch.cesta" "-o" "branch.o") nonzero))
          ($lines (one:findings (str:split "\n" $err)))
          ($located (filter-atom $lines $row (and (== (car-atom $row) "branch.cesta")
                                                   (== (index-atom $row 1) 7)))))
     (ct:require (> (size-atom $located) 0) (MissingBranchLine $err))))

(= (one:compiler $cc)
   (let* (($dir (fixture:dir $cc))
          ($_bad (one:bad-inputs $dir $cc))
          ($_headers (one:included $dir $cc))
          ($rows (one:good $dir $cc))
          ($_branch (one:branch $dir $cc))
          ($routed ("error" "note" "warning" "cesta" "header" "link" "ast")))
     (JsonObject ((JsonPair "compiler" $cc) (JsonPair "routed" (JsonArray $routed))
                  (JsonPair "debug_rows" $rows) (JsonPair "gdb" true)))))

(= (one:suite)
   (let* (($rows (map-atom ("gcc" "clang") $cc (one:compiler $cc)))
          ($_checked (ct:require (== (size-atom $rows) 2) MissingCompiler))
          ($_saved (ct:summary "one-language-tests/summary.json" (JsonObject ((JsonPair "records" (JsonArray $rows)))))))
     (Passed "Cesta routed diagnostics, source excerpts, assertions, DWARF lines, GDB and exports to authored code under GCC and Clang")))

!(ct:begin "one-language")
!(ct:check (collapse (one:suite)))
