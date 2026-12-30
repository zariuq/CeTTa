; Inspect GNU Make's expanded dependency graph. A dry run of test-wire
; requests the make database without running the wire test or building it.
!(import! &self "cesta_test.metta")

(= (tiers:database)
   (let* (($path (system:getenv-or-default "PATH" "/usr/bin:/bin"))
          ($environment (("PATH" $path) ("LC_ALL" "C")))
          (($status $database $err)
             (ct:status ("make" "-rpn" "-f" "Makefile" "test-wire") ((cwd (ct:root)) (env $environment))))
          ($_read (ct:require (== $status 0) (MakeDatabase $status $err)))
          (($_front $body) (str:split "\n# Files\n" $database))
          (($rules $_back) (str:split "\n# files hash-table stats:" $body)))
     $rules))

(= (tiers:list $file)
   (let* (($path (ct:source (str:concat "tests/fixtures/" $file)))
          ($items (str:split-whitespace (ct:read $path)))
          ($_valid (ct:require (and (not (== $items ())) (== $items (unique-atom $items)))
                              (InvalidGateList $file))))
     $items))

; The database also prints undeclared prerequisites as empty targets
; preceded by '# Not a target:'. Keep the prerequisite, never the fake rule.
(= (tiers:rule $line)
   (case (str:split-whitespace $line)
     (((cons $tag $deps)
       (case (str:split ":" $tag)
         ((($name "")
           (if (or (== $name "") (or (ct:contains $name "#") (ct:contains $name "="))) ()
             (($name (unique-atom $deps)))))
          ($_ ()))))
      ($_ ()))))

(= (tiers:rows $text)
   (let* (($raw (ct:replace $text "# Not a target:\n" "# "))
          ($lines (str:split "\n" $raw)))
     (foldl-atom $lines () $rows $line
       (if (or (== $line "") (or (str:starts-with $line "#")
              (or (str:starts-with $line "\t") (str:starts-with $line " "))))
           $rows (union-atom (tiers:rule $line) $rows)))))

(= (tiers:test-target $name)
   (and (and (str:starts-with $name "test-") (> (str:byte-length $name) 5))
        (== (str:trim-chars "abcdefghijklmnopqrstuvwxyz0123456789-" "both" $name) "")))

(= (tiers:dependencies $rows $root)
   (let $rules (filter-atom $rows ($name $_deps) (== $name $root))
     (map-atom $rules ($_name $deps) $deps)))

; Revisit each node at most once, including cycles shared by several targets.
(= (tiers:closure $rows $frontier $seen)
   (if (== $frontier ()) $seen
     (let* (($reached (union-atom $seen $frontier))
            ($direct (foldl-atom $rows () $out ($name $deps)
                      (if (== (intersection-atom ($name) $frontier) ()) $out (union-atom $out $deps))))
            ($next (subtraction-atom (unique-atom $direct) $reached)))
       (tiers:closure $rows $next $reached))))

(= (tiers:indirect $rows $heavy $roots)
   (case $roots
     ((() Valid)
      ((cons $root $rest)
       (let* (($reached (tiers:closure $rows ($root) ()))
              ($forbidden (intersection-atom $heavy $reached)))
         (if (== $forbidden ()) (tiers:indirect $rows $heavy $rest) (Indirect $root $forbidden)))))))

(= (tiers:inspect $rows $previous $heavy $check $test $qualify)
   (let* (($all (unique-atom (map-atom $rows ($name $_deps) $name)))
          ($targets (filter-atom $all $name (tiers:test-target $name)))
          ($outside (union-atom (subtraction-atom $check $test) (subtraction-atom $test $qualify)))
          ($missing (subtraction-atom $previous $qualify))
          ($orphans (subtraction-atom $targets $qualify))
          ($early (intersection-atom $heavy (unique-atom (union-atom $check $test))))
          ($undefined (subtraction-atom $qualify $targets))
          ($checks ((NotNested $outside) (Dropped $missing) (Orphans $orphans)
                    (TooEarly $early) (Undefined $undefined)))
          ($issues (filter-atom $checks ($_tag $cases) (not (== $cases ())))))
     (if (not (== $issues ())) (car-atom $issues)
       (case (tiers:indirect $rows $heavy ("all" "check" "test"))
         ((Valid (Valid (size-atom $check) (size-atom $test) (size-atom $qualify)))
          ($bad $bad))))))

(= (tiers:audit $text $previous $heavy)
   (let* (($rows (tiers:rows $text))
          ($groups (map-atom ("check" "test" "qualify") $root (tiers:dependencies $rows $root))))
     (case $groups
       (((($check) ($test) ($qualify)) (tiers:inspect $rows $previous $heavy $check $test $qualify))
        ($_ (RuleCount (map-atom $groups $group (size-atom $group))))))))

(= (tiers:mutations)
   (("check: test-old" "check: test-old\ncheck: test-old" (RuleCount (2 1 1)))
    ("test: test-old test-fast" "test: test-fast" (NotNested ("test-old")))
    ("test-old" "" (Dropped ("test-old")))
    ("test-fast:" "test-unused:\ntest-fast:" (Orphans ("test-unused")))
    ("test: test-old test-fast" "test: test-old test-fast test-model" (TooEarly ("test-model")))
    ("test-model:" "# Not a target:\ntest-model:" (Undefined ("test-model")))
    ("helper: common" "helper: common test-model" (Indirect "all" ("test-model")))
    ("local: alternate" "local: alternate test-model" (Indirect "check" ("test-model")))
    ("test-fast:" "test-fast: test-model" (Indirect "test" ("test-model")))))

(= (tiers:controls)
   (let* (($small (str:join "\n" (
                   "all: common" "common: helper" "helper: common"
                   "check: test-old" "test: test-old test-fast" "qualify: test-old test-fast test-model"
                   "test-old: local" "local: alternate" "alternate: local"
                   "test-fast:" "test-model:" "\ttest-recipe: test-model" "# test-comment:")))
          ($previous ("test-old"))
          ($heavy ("test-model"))
          ($before (tiers:audit $small $previous $heavy))
          ($_valid (ct:require (== $before (Valid 1 2 3)) (ControlGraph $before)))
          ($refused (map-atom (tiers:mutations) ($old $new $wanted)
                     (let* (($mutant (ct:replace $small $old $new))
                            ($actual (tiers:audit $mutant $previous $heavy)))
                       (ct:require (== $actual $wanted) (MissedGateMutation $old $new $wanted $actual))))))
     (size-atom $refused)))

(= (tiers:main)
   (let* (($controls (tiers:controls))
          ($previous (tiers:list "previous_gates.txt"))
          ($heavy (tiers:list "qualification_only.txt"))
          ($result (tiers:audit (tiers:database) $previous $heavy)))
     (case $result
       (((Valid $check $test $qualify)
         (Passed (format-args "Make tiers retain {} prior gates with {} in check, {} in test and {} in qualify. Rejected {} graph mutations."
                              ((size-atom $previous) $check $test $qualify $controls))))
        ($bad (ct:fail (InvalidTestTiers $bad)))))))

!(ct:begin "test-tiers")
!(ct:check (collapse (tiers:main)))
