; Follow returns and ownership through the finite switch examples. This
; is an executable control for the emitted events, separate from the
; proof of admission for the full ownership language.
!(import! &self "ownership_cases.metta")
!(ct:begin "switch-exhaustive")

(= (total:code)
   (str:concat (oc:heap-c) (ct:read (ct:source "tests/ownership/exhaustive-switch.inc"))))
(= (total:contracts) (str:concat (oc:heap-contract) " (function label (returns-static))"))

; Enumerate all paths in this fragment. A switch without a default
; continues unchanged on no match. A break exits its own switch only.
(= (total:sequence $events $states)
   (foldl-atom $events $states $before $event
     (ow:flatten (map-atom $before $state (total:step $event $state)))))
(= (total:resume $state)
   (case $state (((broke $owner) (running $owner)) ($_ $state))))
(= (total:switch $kind $arms $state)
   (let* (($initial (if (== $kind switch-total) () ($state)))
          ($paths (foldl-atom $arms $initial $out $arm
                     (let (cons arm $events) $arm
                       (append $out (total:sequence $events ($state)))))))
     (map-atom $paths $end (total:resume $end))))

; Pair a release event with the actual disposal of the same root.
(= (total:step $event $state)
   (case $state
     (((running $owner)
       (case $event
         (((return) ((returned $owner)))
          ((arm-exit) ((broke $owner)))
          ((branch (cons then $left) (cons else $right))
           (append (total:sequence $left ($state)) (total:sequence $right ($state))))
          ((cons switch-total $arms) (total:switch switch-total $arms $state))
          ((cons switch $arms) (total:switch switch $arms $state))
          ((invoke reserve (arguments (value)))
           (if (== $owner empty-hand) ((running requested)) ((invalid $event))))
          ((root $id $_size write heap $allocator)
           (if (== $owner requested) ((running (held $id $allocator))) ((invalid $event))))
          ((release $id $allocator)
           (if (== $owner (held $id $allocator)) ((running (pending $id))) ((invalid $event))))
          ((invoke dispose (arguments (released $id)))
           (if (== $owner (pending $id)) ((running disposed)) ((invalid $event))))
          ((root $_id $_size $_access local 0) ($state))
          ((cons access $_fields) ($state))
          ((cons result $_fields) ($state))
          ((end $_root) ($state))
          ($_ (ct:fail (UnknownSwitchEvent $event))))))
      ($_ ($state)))))
(= (total:paths $body) (total:sequence (cdr-atom $body) ((running empty-hand))))
(= (total:body $function)
   (let $body (car-atom (reverse $function))
     (if (== (car-atom $body) body) $body (ct:fail (MissingFunctionBody $function)))))
(= (total:expect $function $n)
   (let* (($name (index-atom $function 1))
          ($end (if (== $name release) disposed empty-hand))
          ($paths (total:paths (total:body $function)))
          ($bad (filter-atom $paths $state (not (== $state (returned $end)))))
          ($_all (ct:require (and (== (size-atom $paths) $n) (== $bad ())) (Paths $name $n $paths))))
     $n))

(= (total:challenge $release)
   (let* (($body (total:body $release))
          ($altered (map-atom $body $term
                      (case $term (((cons switch-total $arms) (cons-atom switch $arms)) ($_ $term)))))
          ($paths (total:paths $altered))
          ($leaks (filter-atom $paths $state (case $state (((running (held $_root $_alloc)) true) ($_ false)))))
          ($_unmatched (ct:require (and (== (size-atom $paths) 4) (== (size-atom $leaks) 1))
                                    (ExpectedNoMatchLeak $paths)))
          ($bad (ct:replace-once (total:code) "default:dispose(p);return;" "default:return;"))
          ($src (ow:authored "leak" $bad (total:contracts))))
     (ct:refuse ((ct:cesta) "export-c" $src "--std=c11" "-o" (ct:file "leak.c"))
                "owned allocation leaves scope")))
(= (total:inspect $plan)
   (let* (($items (list:drop 3 $plan))
          ($foreign (filter-atom $items $item (== (car-atom $item) foreign)))
          ($functions (filter-atom $items $item (== (car-atom $item) function)))
          ($_imports (ct:require (== (map-atom $foreign $f (index-atom $f 1)) (reserve dispose)) WrongImports))
          ($names (map-atom $functions $f (index-atom $f 1)))
          ($_names (ct:require (== $names (grouped nested label release with_break)) (Functions $names)))
          ($expected (2 3 2 3 2))
          ($paths (foldl-atom (list:range 5) 0 $n $i
                    (+ $n (total:expect (index-atom $functions $i) (index-atom $expected $i)))))
          ($_altered (total:challenge (index-atom $functions 3))))
     $paths))

(= (total:host)
   (str:join "\n"
     ("#include <assert.h>"
      "#include <string.h>"
      "static int object, denied, live, disposed;"
      "void *reserve(unsigned long n) { assert(n == 4 && !live); live = !denied; return denied ? 0 : &object; }"
      "void dispose(void *p) { assert(disposed++ == 0 && (live ? p == &object : !p)); live = 0; }"
      "int grouped(int); int nested(int,int); const char *label(int); void release(int); int with_break(int);"
      "int main(void) {"
      "  for (int n = -1; n <= 3; ++n) {"
      "    assert(grouped(n) == ((n == 0 || n == 1) ? 7 : 9));"
      "    assert(nested(n, 1) == (n == 0 ? 3 : 9) && nested(n, 0) == (n == 0 ? 4 : 9));"
      "    assert(!strcmp(label(n), n == 0 ? \"zero\" : \"other\"));"
      "    assert(with_break(n) == (n == 0 ? 7 : 9));"
      "    for (denied = 0; denied <= 1; ++denied) {"
      "      disposed = 0; release(n); assert(!live && disposed == 1);"
      "    }"
      "  }"
      "  return 0;"
      "}" "")))
(= (total:run $cc $c $host)
   (let* (($exe (ct:file (str:concat "run-" $cc)))
          ($_compile (ct:run ($cc "-std=c11" "-O2" "-Werror" $c $host "-o" $exe) 0))
          ($_run (ct:run ($exe) 0)))
     10))
(= (total:test)
   (let* (($src (ow:authored "switch" (total:code) (total:contracts)))
          ($c (ct:file "switch.c")) ($file (ct:file "switch.plan"))
          ($_emit (ct:run ((ct:cesta) "export-c" $src "--std=c11" "-o" $c "--plan" $file) 0))
          ($_switch (ct:require (ct:contains (ct:read $file) "(switch-total") MissingExhaustiveSwitch))
          ($paths (total:inspect (ow:plan $file)))
          ($host (ct:file "host.c")) ($_write (ct:write $host (total:host)))
          ($runs (foldl-atom (ow:compilers) 0 $sum $cc (+ $sum (total:run $cc $c $host))))
          ($_coverage (ct:require (== ($paths $runs) (12 20)) (Coverage $paths $runs)))
          ($_save (ct:summary "ownership-switch-exhaustive/native.json"
                    (JsonObject ((JsonPair "functions" 5) (JsonPair "paths" $paths) (JsonPair "release_calls" $runs)
                                 (JsonPair "no_match_leak_detected" true) (JsonPair "omitted_dispose_refused" true))))))
     (Passed "Exhaustive switches covered 12 paths in 5 plans, 20 release calls, a spurious no-match path and an omitted disposal.")))
!(ct:check (collapse (total:test)))
