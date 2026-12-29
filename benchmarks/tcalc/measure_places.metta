; Run with cetta --no-results --lang petta benchmarks/tcalc/measure_places.metta
;   [BINARY ...] [--size 100] [--repeat 1] [--perf] [--timeout SECONDS]
; Checks lexical-place scaling across PeTTa/HE control forms, admissible
; user-defined operations, constructors, and an Atom-parameter negative control.
!(import! &self "process_metrics.metta")

(= (places:wrap-body $n $i $open $close)
   (if (> $i $n) (format-args "$x{}" ($n))
       (let $prev (if (== $i 1) "0" (format-args "(+ $x{} 1)" ((- $i 1))))
         (str:join "" ("(let $x" (repr $i) " " $prev " " $open
                       (places:wrap-body $n (+ $i 1) $open $close) $close ")")))))

(= (places:ctor-answer $n $i $leaf)
   (if (> $i $n) $leaf
       (str:join "" ("(Wrap " (places:ctor-answer $n (+ $i 1) $leaf) ")"))))

(= (places:lambda-hdr $n $i)
   (if (> $i $n) (format-args "$x{}" ($n))
       (str:join "" ("(|-> ($x" (repr $i) ") " (places:lambda-hdr $n (+ $i 1)) ")"))))

(= (places:lambda-app $n $i $inner)
   (if (> $i $n) $inner
       (places:lambda-app $n (+ $i 1) (str:join "" ("(" $inner " 1)")))))

(= (places:let-star-binds $n $i)
   (if (> $i $n) ""
       (let $rhs (if (== $i 1) "0" (format-args "(+ $x{} 1)" ((- $i 1))))
         (str:join "" ("($x" (repr $i) " " $rhs ") "
                       (places:let-star-binds $n (+ $i 1)))))))

(= (places:case $kind $n)
   (let $ans (- $n 1)
     (case $kind
       (("petta-user-wrap-untyped"
         (Case "petta"
           (str:join "" ("(= (u-wrap $x) $x)\n!"
                         (places:wrap-body $n 1 "(u-wrap " ")") "\n"))
           (format-args "{}\n" ($ans))))
        ("petta-user-wrap-typed"
         (Case "petta"
           (str:join "" ("(: u-wrap (-> Number Number))\n(= (u-wrap $x) $x)\n!"
                         (places:wrap-body $n 1 "(u-wrap " ")") "\n"))
           (format-args "{}\n" ($ans))))
        ("petta-constructor-wrap"
         (Case "petta"
           (str:join "" ("!" (places:wrap-body $n 1 "(Wrap " ")") "\n"))
           (str:join "" ((places:ctor-answer $n 1 (repr $ans)) "\n"))))
        ("petta-atom-param-neg-control"
         (Case "petta"
           (str:join "" ("(: keep-raw (-> Atom Atom))\n(= (keep-raw $a) (Box $a))\n(= (boom $v) (EXPLODED $v))\n!"
                         (places:wrap-body $n 1 "" "") "\n"
                         "!(let* (($a 1) ($b (+ $a 2))) (keep-raw (pair $a (boom $b))))\n"))
           (format-args "{}\n(Box (pair 1 (boom 3)))\n" ($ans))))
        ("petta-lambda-curried"
         (Case "petta"
           (str:join "" ("!" (places:lambda-app $n 1 (places:lambda-hdr $n 1)) "\n"))
           "1\n"))
        ("he-user-wrap-untyped"
         (Case "he"
           (str:join "" ("(= (u-wrap $x) $x)\n!"
                         (places:wrap-body $n 1 "(u-wrap " ")") "\n"))
           (format-args "[{}]\n" ($ans))))
        ("he-let-star-top"
         (Case "he"
           (str:join "" ("!(let* (" (places:let-star-binds $n 1) ") $x" (repr $n) ")\n"))
           (format-args "[{}]\n" ($ans))))))))

(= (places:trial $binary $kind $lang $n $hash $expected $trial)
   (let* (((CheckedOutput $stdout $metrics)
           (bench:measure $binary ("--lang" $lang (bench:path "input"))))
          ($_checked (bench:require (== $stdout $expected)
                       (wrong-places $kind $trial $expected $stdout))))
     (bench:report $binary
       ((JsonPair "case" $kind) (JsonPair "lang" $lang)
        (JsonPair "size" $n) (JsonPair "input" $hash)
        (JsonPair "trial" $trial)) $metrics)))

(= (places:measure $bins $kind)
   (let* (($n (bench:option "--size" 100))
          ((Case $lang $src $answers) (places:case $kind $n))
          ($_file (bench:write (bench:path "input") $src))
          ($hash (str:sha256 $src)))
     (bench:trials $bins (bench:option "--repeat" 1)
       (|-> ($trial $order)
         (bench:each $order
           (|-> ($bin) (places:trial $bin $kind $lang $n $hash $answers $trial)))))))

(= (bench:work $bins)
   (bench:each ("petta-user-wrap-untyped"
                "petta-user-wrap-typed"
                "petta-constructor-wrap"
                "petta-atom-param-neg-control"
                "petta-lambda-curried"
                "he-user-wrap-untyped"
                "he-let-star-top")
     (|-> ($kind) (places:measure $bins $kind))))

!(bench:run ("--size"))
