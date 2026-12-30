; Check ownership at the C interface and compare with a counted provider
; which can detect a lost share even when the program returns the right value.
!(import! &self "ownership_test.metta")
!(import! &self "diagnostic_test.metta")

(= (counted:read $name)
   (ct:read (ct:source (str:concat "tests/ownership/counted/" $name))))
(= (counted:flags) ("-std=c11" "-Wall" "-Wextra" "-Wno-unused-value" "-g"
                    "-O1" "-fsanitize=address,undefined" "-fno-sanitize-recover=all" "-fno-pie"))

(= (counted:selection)
   (case (map-atom (cdr-atom (system:args)) $arg (str:concat $arg ""))
     ((() all)
      (("--quick") ("read_and_add_a_share" "pass_on" "endless_loop" "leak" "double_release"
                     "write_what_is_shared" "declared_twice_differently"))
      (("--case" $name) ($name))
      ($args (ct:fail (UnknownArguments $args))))))

(= (counted:rows $doc $key $n $selection)
   (let* (((JsonObject $pairs) (diag:field $doc $key))
          ($_count (ct:require (== (size-atom $pairs) $n) (IncompleteCases $key $n)))
          ($rows (map-atom $pairs (JsonPair $name (JsonArray $row)) (cons-atom $name $row))))
     (if (== $selection all) $rows
         (filter-atom $rows $row (ct:member (car-atom $row) $selection)))))

(= (counted:unit $name $source $contracts)
   (let* (($path (ct:file (str:concat $name ".c")))
          ($_source (ct:write $path (str:join "\n" ("#include \"obj.h\"" $source ""))))
          ($_claims (ct:write (str:concat $path ".ownership")
                       (str:join "" ("(cesta ownership-unit/1 (check-all) " $contracts ")\n")))))
     $path))

(= (counted:compile $cc $stem $name $source $contracts $status)
   (let* (($decl (ct:replace $contracts "(function f " (format-args "(function f_{} " ($name))))
          ($file (counted:unit $stem $source $decl))
          ($object (ct:file (str:concat $stem ".o")))
          ($tail ("-I" (ct:work) (str:concat "-Df=f_" $name) "-c" $file "-o" $object))
          (($_out $err) (ct:run (append (ow:driver $cc) (append (counted:flags) $tail)) $status)))
     (if (== $status 0) $object (car-atom (str:split "\n" $err)))))

(= (counted:driver $name $code $call)
   (let* ((($entry) (filter-atom (str:split "\n" $code) $line (ct:contains $line " f(")))
          ($signature (car-atom (str:split ")" $entry))))
     (str:join "" ("#define f f_" $name "\n" $signature ");\nstatic int run_" $name "(void) { "
                   $call " }\n#undef f\n"))))

(= (counted:positive $cc $cases)
   (let* (($objects (map-atom $cases ($name $source $contracts $_call)
                 (counted:compile $cc (format-args "{}-{}" ($name $cc)) $name $source $contracts 0)))
          ($drivers (map-atom $cases ($name $source $_contracts $call) (counted:driver $name $source $call)))
          ($checks (map-atom $cases ($name $_source $_contracts $_call)
                  (str:join "" ("  if (!run_" $name "() || live) { printf(\"" $name
                                ": %zu objects left\\n\", live); return 1; }\n"))))
          ($main (ct:file (format-args "main-{}.c" ($cc))))
          ($program (ct:file (str:concat "main-" $cc)))
          ($_write (ct:write $main (str:join "" ((counted:read "driver.inc") (str:join "" $drivers)
                                  "int main(void) {\n" (str:join "" $checks) "  return 0;\n}\n"))))
          ($args (append ("-no-pie" "-I" (ct:work) $main (ct:file "obj.c")) (append $objects ("-o" $program))))
          ($_built (ct:run (cons-atom $cc (append (counted:flags) $args)) 0)))
     (ct:run ($program) 0)))

(= (counted:negative $cc $row)
   (let* (($name (index-atom $row 0))
          ($source (index-atom $row 1))
          ($stem (format-args "{}-{}" ($name $cc)))
          ($reason (counted:compile $cc $stem $name $source (index-atom $row 2) nonzero))
          ($message (ct:replace (index-atom $row 3) "{file}" (ct:file (str:concat $stem ".c"))))
          ($_meaning (ct:require (ct:contains $reason $message) (WrongRefusal $name $message $reason))))
     (if (== (size-atom $row) 4)
         (ct:require (ct:contains $reason "ownership") (NotAnOwnershipError $name $reason))
         (let* (($lines (str:split "\n" $source))
                (($i) (filter-atom (list:range (size-atom $lines)) $index
                         (ct:contains (index-atom $lines $index) "/*!*/")))
                ($where (format-args "{}.c:{}: " ($stem (+ 2 $i)))))
           (ct:require (ct:contains $reason $where) (WrongLine $name $where $reason))))))

(= (counted:run $cc $positive $negative)
   (let $_ (if (== $positive ()) true (counted:positive $cc $positive))
     (map-atom $negative $row (counted:negative $cc $row))))

; Only the intentionally erroneous plain C controls may stop under a
; sanitizer. A failed launch or truncated diagnostic never counts.
(= (counted:outcome $program)
   (let* (($env (filter-atom (system:environ) $pair (not (== (car-atom $pair) "ASAN_OPTIONS"))))
          ($opts ((env (cons-atom ("ASAN_OPTIONS" "detect_leaks=0") $env)))))
     (case (proc:run ($program) $opts)
       (((proc:result $end proc:normal $_out $err
            (proc:capture $oc $oc $ec $ec proc:eof proc:eof (proc:input 0 0)))
         (case $end
           (((proc:exited 3) "wrong value")
            ((proc:exited 4) "leak")
            ((proc:signaled $_sig) "stopped")
            ((proc:exited $rc)
             (if (and (> $rc 0) (or (ct:contains $err "Sanitizer") (ct:contains $err "runtime error")))
                 "stopped" (ct:fail (UnexpectedRun $program $rc $err))))
            ($_ (ct:fail (BadTermination $program $end))))))
        ($bad (ct:fail (MissingControl $program $bad)))))))

(= (counted:control ($name $code $_contract $_message $call $expected))
   (let* (($source (ct:file (str:concat $name "-run.c")))
          ($program (ct:file (str:concat $name "-run")))
          ($_write (ct:write $source (str:join "" ((counted:read "driver.inc")
            (counted:driver $name $code $call) "#define f f_" $name "\n" $code
            "\nint main(void) { if (!run_" $name "()) return 3; return live ? 4 : 0; }\n"))))
          ($args ("-w" "-no-pie" "-I" (ct:work) $source (ct:file "obj.c") "-o" $program))
          ($_built (ct:run (cons-atom "gcc" (append (counted:flags) $args)) 0))
          ($actual (counted:outcome $program)))
     (ct:require (== $actual $expected) (BadRuntimeControl $name $expected $actual))))

(= (counted:export ($name $code $contract $_call))
   (let* (($src (ow:authored $name (str:concat "#include \"obj.h\"\n" $code) $contract))
          ($plan (ct:file (str:concat $name ".plan")))
          ($c (ct:file (str:concat $name "-out.c")))
          ($_emit (ct:run ((ct:cesta) "export-c" $src "--std=c11" "-o" $c "--plan" $plan "--" "-I" (ct:work)) 0)))
     (ct:require (> (str:byte-length (ct:read $plan)) 0) (EmptyPlan $name))))

; Compare peak resident memory for a family and the same family at
; twice its depth. The bound is relative to the smaller program.
(= (counted:growth-source branches $depth)
   (let $arms (map-atom (list:range (* 10 $depth)) $i
          (str:join "" (" if (n == " (repr $i) ") { Obj *y = leaf(" (repr $i)
                         "); unref(x); x = y; } else if (is_small(x)) n++;")))
     (str:join "" ("Fresh f(Given x, int n) {" (str:join "" $arms) " return x; }"))))
(= (counted:nested $kind $depth)
   (let* (($head (if (== $kind doLoop) "do {" "while (n--) {"))
          ($tail (if (== $kind doLoop) "} while (n--);" "}"))
          ($body (foldl-atom (reverse (list:range $depth)) " (void)n;" $inner $i
             (str:join "" (" Obj *v" (repr $i) " = small(0); " $head " v" (repr $i)
                            " = first(p); if (is_small(v" (repr $i) ")) continue;" $inner
                            " if (n == " (repr $i) ") break; " $tail)))))
     (str:join "" ("void f(Lent p, int n) {" $body " }"))))
(= (counted:growth-source doLoop $n) (counted:nested doLoop $n))
(= (counted:growth-source whileLoop $n) (counted:nested whileLoop $n))
(= (counted:peak $kind $n)
   (let* (($source (counted:unit (format-args "{}{}" ($kind $n)) (counted:growth-source $kind $n) ""))
          ($usage (ct:file "peak"))
          ($_run (ct:run ("time" "-f" "%M" "-o" $usage (ct:cesta) "cc" "--cc" "gcc"
                          "-std=c11" "-w" "-I" (ct:work) "-fsyntax-only" $source) 0)))
     (str:string->number (str:trim (ct:read $usage)))))
(= (counted:growth ($kind $size))
   (let* (($a (counted:peak $kind $size))
          ($b (counted:peak $kind (* 2 $size))))
     (ct:require (and (> $a 0) (and (> $b 0) (< $b (* 4 $a)))) (UnboundedGrowth $kind $a $b))))

(= (counted:main)
   (let* (($_begin (ct:begin "counted"))
          ($_provider (map-atom ("obj.h" "obj.h.ownership" "obj.c") $f (ct:write (ct:file $f) (counted:read $f))))
          ($data (diag:object (counted:read "cases.json")))
          ($selection (counted:selection))
          ($plans (counted:rows $data "ACCEPTED" 63 $selection))
          ($ok (append $plans (counted:rows $data "WITHOUT_PLAN" 1 $selection)))
          ($bad (counted:rows $data "REFUSED" 47 $selection))
          ($contracts (counted:rows $data "CONTRACTS" 10 $selection))
          ($no (append $bad $contracts))
          ($n (+ (size-atom $ok) (size-atom $no)))
          ($_cases (ct:require (== $n (if (== $selection all) 121 (size-atom $selection))) (CaseCount $n $selection)))
          ($_checks (map-atom (ow:compilers) $cc (counted:run $cc $ok $no)))
          ($wrong (filter-atom $bad $r (not (== (index-atom $r 5) ""))))
          ($_examples (map-atom $wrong $row (counted:control $row)))
          ($_growth (if (== $selection all)
                        (map-atom ((whileLoop 5) (doLoop 4) (branches 8)) $g (counted:growth $g)) true))
          ($_plans (map-atom $plans $row (counted:export $row))))
     (Passed (format-args "Counted ownership under GCC and Clang, {} accepted, {} refused, {} runtime controls, {} contracts rejected and {} plans."
               ((size-atom $ok) (size-atom $bad) (size-atom $wrong) (size-atom $contracts) (size-atom $plans))))))
!(ct:check (collapse (counted:main)))
