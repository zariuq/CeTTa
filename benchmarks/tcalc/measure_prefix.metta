; cetta --no-results --lang petta benchmarks/tcalc/measure_prefix.metta
;   [BINARY ...] [--size 256 | --fields N | --named-fields N |
;                 --template-fields N | --judgment-fields N | --lemma-fields N]
;   [--layers 1]
;   [--repeat 3] [--perf] [--timeout SECONDS]
; Apply a visible chain of abstractions to --size distinct arguments in
; the endpoint sort of a proof. A written sort permits 4096 contractions.
; With --fields N (N >= 2), every later field has a type depending on
; the first. --named-fields N writes the same telescope with the names
; x0, ..., x(N-1). --template-fields N reads a typed rewrite whose
; output uses N distinct fields and checks the full ordered witness.
; Its later fields refer back by half the telescope width. With
; --judgment-fields N the same sorts appear on a judgment mode.
; --lemma-fields N checks and cites a lemma with N parameters.
; Changing its last parameter invalidates the lemma.
; --layers D puts each reference under D constructors in any of these
; cases. The final field changes in the negative case.
; The constructor has the expected sort written out, including the last
; binder or pending argument. Changing one field must prevent the proof.
!(import! &self "process_metrics.metta")

(= (prefix:source $n $args $extra $sort)
   (let* (($open (bench:text 0 $n (|-> ($_) "(lam ")))
          ($close (bench:text 0 $n (|-> ($_) ")")))
          ($body (bench:text 0 $n (|-> ($i) (str:concat " ^" (repr (- (- $n 1) $i)))))))
     (str:join ""
       ("(native-binder lam) (step one) (budget 12)\n"
        "(result-sort \"x\" " $sort ")\n"
        "(prove (@apply " $open "(pack" $body ")" $close $args $extra ") (\"x\") ~>* (\"x\"))\n"))))

(= (prefix:sort $case $args)
   (case $case
     (("partial" (str:join "" ("(lam (pack" $args " ^0))")))
      ("extra" (str:join "" ("(@apply (pack" $args ") tail)")))
      ($_ (str:join "" ("(pack" $args ")"))))))

(= (prefix:trial $binary $fields $expected $k)
   (let* (((CheckedOutput $out $measurements)
           (bench:measure $binary ("--lang" "tcalc" (bench:path "input"))))
          ($_same (bench:require (== $out $expected) (unexpected-result $fields $k))))
     (bench:report $binary (cons-atom (JsonPair "trial" $k) $fields) $measurements)))

(= (prefix:run $binaries $fields $program $expected)
   (let* (($_write (bench:write (bench:path "input") $program))
          ($row (append $fields ((JsonPair "input" (str:sha256 $program))
                                 (JsonPair "output" (str:sha256 $expected))))))
     (bench:trials $binaries (bench:option "--repeat" 3)
       (|-> ($k $bins)
         (bench:each $bins (|-> ($binary) (prefix:trial $binary $row $expected $k)))))))

(= (prefix:measure $binaries $case $n)
   (let* (($arity (if (== $case "partial") (+ $n 1) $n))
          ($extra (if (== $case "extra") " tail" ""))
          ($bad (== $case "changed"))
          ($rest (bench:text 1 $n (|-> ($i) (str:concat " a" (repr $i)))))
          ($args (str:concat " a0" $rest))
          ($sort (prefix:sort $case (if $bad (str:concat " b0" $rest) $args)))
          ($program (prefix:source $arity $args $extra $sort))
          ($expected (if $bad "(proof refused (work 1))\n" "(witness)\n(proof proved (work 6))\n"))
          ($fields ((JsonPair "case" $case) (JsonPair "size" $n)
                    (JsonPair "binders" $arity) (JsonPair "opened" $n)
                    (JsonPair "work" (if $bad 1 6)))))
     (prefix:run $binaries $fields $program $expected)))

(= (fields:telescope $n $named $name $domain)
   (let* (($last (- $n 1))
          ($head (if $named "x0." "lam"))
          ($types (bench:text 0 $last
                    (|-> ($i)
                      (let $bind (if $named (format-args "x{}." ((+ 1 $i))) "lam")
                        (str:join "" ("(Pi " ($domain (+ 1 $i)) " (" $bind " "))))))
          ($close (bench:text 0 $n (|-> ($_) "))"))))
     (str:join "" ("(telescope " $name "(Pi \"T\" (" $head " " $types "(result \"T\")" $close ")\n"))))

; The same outer parameter has a greater index under each successive binder.
(= (fields:source $n $bad $named $layers)
   (let* (($last (- $n 1))
          ($open (bench:text 0 $layers (|-> ($_) "(\"F\" ")))
          ($end (bench:text 0 $layers (|-> ($_) ")")))
          ($middle (bench:text 1 $last (|-> ($_) " (\"b\")")))
          ($call (str:join "" ("(\"c\" (\"a\")" $middle (if $bad " (\"a\"))" " (\"b\"))")))))
     (str:join ""
       ((format-args "(native-binder lam) (step one) (budget {})\n" ((+ 16 (* 4 $n))))
        "(result-sort \"a\" \"T\") (result-sort \"b\" " $open "(\"a\")" $end ")\n"
        (fields:telescope $n $named "\"c\" "
          (|-> ($i) (str:join "" ($open (if $named "x0" (str:concat "^" (repr (- $i 1)))) $end))))
        "(prove \"T\" " $call " ~>* " $call ")\n"))))

(= (fields:measure $bins $n $bad $named)
   (let* (($work (if $bad (+ $n 1) (+ (* 3 $n) 10)))
          ($layers (bench:option "--layers" 1))
          ($form (if $bad "(proof refused (work {}))\n" "(witness)\n(proof proved (work {}))\n"))
          ($expected (format-args $form ($work)))
          ($fields ((JsonPair "case" (if $bad "changed-field" "dependent"))
                    (JsonPair "spelling" (if $named "named" "index"))
                    (JsonPair "layers" $layers)
                    (JsonPair "fields" $n) (JsonPair "work" $work))))
     (prefix:run $bins $fields (fields:source $n $bad $named $layers) $expected)))

(= (fields:earlier $i $gap $open $end $named)
   (if (< $i $gap) "\"T\""
     (let* (($j (- $i $gap))
            ($value (if $named (format-args "x{}" ($j))
                        (if (== $j 0) "(\"a\")" (format-args "(\"b{}\")" ($j))))))
       (str:join "" ($open $value $end)))))

(= (fields:layout $n $layers $name)
   (let* (($open (bench:text 0 $layers (|-> ($_) "(\"F\" ")))
          ($end (bench:text 0 $layers (|-> ($_) ")")))
          ($gap (/ (- $n (% $n 2)) 2))
          ($types (bench:text 1 $n
                    (|-> ($i) (format-args "(result-sort \"b{}\" {})\n"
                                  ($i (fields:earlier $i $gap $open $end false))))))
          ($telescope (fields:telescope $n true $name
                        (|-> ($i) (fields:earlier $i $gap $open $end true))))
          ($last (- $n 1))
          ($middle (bench:text 1 $last (|-> ($i) (format-args " (\"b{}\")" ($i)))))
          ($prefix (str:concat "(\"a\")" $middle))
          ($correct (str:concat $prefix (format-args " (\"b{}\")" ($last))))
          ($changed (str:concat $prefix " (\"a\")")))
     (Layout (str:concat "(result-sort \"a\" \"T\")\n" $types) $telescope $correct $changed)))

(= (fields:template $bins $n $bad)
   (let* (($layers (bench:option "--layers" 1))
          ((Layout $types $tel $args $wrong) (fields:layout $n $layers "\"c\" "))
          ($call (format-args "(\"c\" {})" ($args)))
          ($target (if $bad (format-args "(\"c\" {})" ($wrong)) $call))
          ($program (str:join ""
                     ((format-args "(native-binder lam) (step one) (budget {})\n" ((+ 32 (* 6 $n))))
                      $types $tel
                      "(rewrite \"Grow\" (at \"T\" (\"a\") ~> " $call "))\n"
                      "(prove \"T\" (\"a\") ~> " $target ")\n")))
          ($work (if $bad (+ $n 4) (+ (* 5 $n) 16)))
          ($expected (if $bad (format-args "(proof refused (work {}))\n" ($work))
                       (format-args "(witness (rewrite \"Grow\" (at) {}))\n(proof proved (work {}))\n"
                                    ($call $work))))
          ($fields ((JsonPair "case" (if $bad "changed-target" "rewrite"))
                    (JsonPair "spelling" "named") (JsonPair "layers" $layers)
                    (JsonPair "fields" $n) (JsonPair "work" $work))))
     (prefix:run $bins $fields $program $expected)))

; Both questions have an exactly matching inference. The signature must
; still refuse a last argument of the wrong dependent sort.
(= (fields:judgment $bins $n $bad)
   (let* (($layers (bench:option "--layers" 1))
          ((Layout $types $tel $args $wrong) (fields:layout $n $layers ""))
          ($ports (bench:text 0 $n (|-> ($i) (str:concat " " (repr $i)))))
          ($call (format-args "(test {})" ((if $bad $wrong $args))))
          ($program (str:join ""
                     ("(native-binder lam) (budget 100000000)\n" $types
                      "(mode test (in" $ports ") (out) " $tel ")\n"
                      "(infer Show --- " $call ")\n(derive " $call ")\n")))
          ($expected (if $bad "(queried test refused)\n"
                       (str:join ""
                        ("(answer test arguments (evidence 1))\n"
                         "(derivation (inference (sequent 0 (arguments " $args
                         ") (context)) 0 (fresh 0 0) (parents) (reads) (members)))\n"
                         "(evidence 1 Show (parents))\n(queried test answered)\n"))))
          ($fields ((JsonPair "case" (if $bad "changed-port" "judgment"))
                    (JsonPair "spelling" "named") (JsonPair "layers" $layers)
                    (JsonPair "fields" $n) (JsonPair "evidence" (if $bad 0 1)))))
     (prefix:run $bins $fields $program $expected)))

; Bind the lemma parameters in order. Later sorts refer to the first
; group. The query cites this lemma with actual terms of those sorts.
(= (fields:lemma $bins $n $bad)
   (let* (($layers (bench:option "--layers" 1))
          ($last (- $n 1))
          ($gap (/ (- $n (% $n 2)) 2))
          ($open (bench:text 0 $layers (|-> ($_) "(\"F\" ")))
          ($close (bench:text 0 $layers (|-> ($_) ")")))
          ($params (bench:text 0 $last
                     (|-> ($i)
                       (let $sort (if (< $i $gap) "\"T\""
                                      (str:join "" ($open "@" (repr (- $i $gap)) $close)))
                         (format-args " (binding @{} {})" ($i $sort))))))
          ($suffix (if $bad "\"U\"" "\"T\""))
          ($context (format-args "(context{} (binding @{} {}))" ($params $last $suffix)))
          ($args (bench:text 0 $last (|-> ($i) (if (< $i $gap) " (\"a\")" " (\"b\")"))))
          ($program (str:join ""
                     ("(budget 100000000) (step one)\n"
                      "(result-sort \"T\" \"Sort\") (result-sort \"U\" \"Sort\")\n"
                      "(result-sort \"a\" \"T\") (result-sort \"b\" " $open "(\"a\")" $close ")\n"
                      "(mode observe (in 0) (out) (sorts \"T\"))\n(mode show (in 0) (out) (sorts \"T\"))\n"
                      "(infer Show (($x \"T\")) --- (show $x))\n"
                      "(lemma many " $context " (derivation (inference (sequent 1 (arguments @"
                      (repr $last) ") " $context ") 0 (fresh 0 0) (parents))))\n"
                      "(infer Observe (by many (arguments" $args " (\"a\")) (show (\"a\"))) --- (observe (\"a\")))\n"
                      "(query (observe (\"a\")))\n")))
          ($expected (if $bad "(lemma many invalid)\n"
                       (str:join ""
                        ("(lemma many checked)\n(answer observe arguments (evidence 2))\n"
                         "(evidence 1 many (parents))\n(evidence 2 Observe (parents 1))\n"
                         "(queried observe answered)\n"))))
          ($fields ((JsonPair "case" (if $bad "changed-parameter" "lemma"))
                    (JsonPair "spelling" "named") (JsonPair "layers" $layers)
                    (JsonPair "fields" $n) (JsonPair "evidence" (if $bad 0 2)))))
     (prefix:run $bins $fields $program $expected)))

(= (fields:run $bins $n $mode)
   (let* (($_one (bench:require (== (bench:option "--size" none) none) (choose-size-or-fields)))
          ($_count (bench:require (>= $n 2) (expected-at-least-two-fields))))
     (bench:each (false true)
       (|-> ($bad)
         (case $mode
           ((template (fields:template $bins $n $bad))
            (judgment (fields:judgment $bins $n $bad))
            (lemma (fields:lemma $bins $n $bad))
            ($_ (fields:measure $bins $n $bad (== $mode named)))))))))

(= (bench:work $bins)
   (case ((bench:option "--fields" none) (bench:option "--named-fields" none)
          (bench:option "--template-fields" none) (bench:option "--judgment-fields" none)
          (bench:option "--lemma-fields" none))
     (((none none none none none)
       (let* (($n (bench:option "--size" 256))
              ($_field (bench:require (== (bench:option "--layers" none) none) (layers-require-fields)))
              ($_limit (bench:require (<= $n 4096) (declared-sort-step-limit))))
         (bench:each ("full" "partial" "extra" "changed")
           (|-> ($case) (prefix:measure $bins $case $n)))))
      (($n none none none none) (fields:run $bins $n index))
      ((none $n none none none) (fields:run $bins $n named))
      ((none none $n none none) (fields:run $bins $n template))
      ((none none none $n none) (fields:run $bins $n judgment))
      ((none none none none $n) (fields:run $bins $n lemma))
      ($_ (bench:fail (choose-one-field-mode))))))

!(bench:run ("--size" "--fields" "--named-fields" "--template-fields" "--judgment-fields" "--lemma-fields" "--layers"))
