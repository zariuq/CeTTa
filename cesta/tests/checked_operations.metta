; Use unbounded integers to decide the result or expected arithmetic
; failure of every primitive before generating the independent C host.
!(import! &self "cesta_test.metta")
!(import! &self "checked_test.metta")
!(import! &self "checked_operands.metta")
!(import! &self integer)

(= (ops:types)
   (("u8" 8 "uint8_t") ("u16" 16 "uint16_t") ("u32" 32 "uint32_t")
    ("u64" 64 "uint64_t") ("usize" 64 "size_t")))

(= (ops:names) ("add" "sub" "mul" "div" "rem" "shl" "shr"))
(= (ops:rhs $op $type) (if (ct:member $op ("shl" "shr")) "usize" $type))

(= (ops:product $left $right)
   (foldl-atom $left () $rows $a
      (append $rows (map-atom $right $b ($a $b)))))

(= (ops:fit $n $limit)
   (if (and (>= $n 0) (<= $n $limit)) (Value $n) ArithmeticFailure))

; Remove the remainder before dividing so even a quotient above the
; floating-point exact range stays an integer.
(= (ops:math $op $a $b $bits $limit)
   (case $op
     (("add" (ops:fit (+ $a $b) $limit))
      ("sub" (ops:fit (- $a $b) $limit))
      ("mul" (ops:fit (* $a $b) $limit))
      ("div" (if (== $b 0) ArithmeticFailure (Value (/ (- $a (% $a $b)) $b))))
      ("rem" (if (== $b 0) ArithmeticFailure (Value (% $a $b))))
      ("shl" (if (>= $b $bits) ArithmeticFailure (Value (integer:and (integer:shift-left $a $b) $limit))))
      ("shr" (if (>= $b $bits) ArithmeticFailure (Value (integer:shift-right $a $b))))
      ($_ (ct:fail (UnknownOperation $op))))))

(= (ops:declare $type $op)
   (let $rhs (ops:rhs $op $type)
     (format-args "(fn {}_{} (params (a {}) (b {})) (returns {}) (effects) (body (return ({} a b))))"
                  ($op $type $type $rhs $type $op))))

(= (ops:forms)
   (let $declarations (map-atom (ops:types) ($ty $_width $_native)
                (str:join "\n" (map-atom (ops:names) $name (ops:declare $ty $name))))
     (str:join "\n" ("(cesta checked-c/1 (module operations) (failure operations_failure)"
                      (str:join "\n" $declarations)
                      "(fn read (params (s (span u32 read)) (i usize)) (returns u32) (effects) (body (return (at s i))))"
                      "(fn write (params (s (span u32 write)) (i usize) (v u32)) (returns unit) (effects) (body (put s i v) (return)))"
                      ")" ""))))

(= (ops:check $op ($type $bits $c) $limit $right ($a $b))
   (let $call (format-args "operations_{}_{}(({})UINT64_C({}),({})UINT64_C({}))" ($op $type $c $a $right $b))
      (case (ops:math $op $a $b $bits $limit)
        (((Value $n) (str:join "" ("if(setjmp(failure)){return 1;} if((uint64_t)"
                                    $call "!=UINT64_C(" (repr $n) ")){return 2;} ++checks;")))
         (ArithmeticFailure (str:join "" ("if(!setjmp(failure)){(void)" $call ";return 3;} ++checks;")))))))

(= (ops:cases $kind)
   (let* ((($type $bits $ctype) $kind)
          ($limit (- (integer:shift-left 1 $bits) 1))
          ($half (integer:shift-right $limit 1))
          ($boundaries (0 1 2 $half (+ $half 1) (- $limit 1) $limit))
          ($pairs (append (ops:product $boundaries $boundaries) (ops:sample $type)))
          ($shift (ops:product $boundaries (0 1 (- $bits 1) $bits (+ $bits 1))))
          ($_n (ct:require (== (size-atom $pairs) 81) (WrongOperandCount $type))))
     (foldl-atom (ops:names) (0 ()) ($total $blocks) $op
       (let* (($rhs (ops:rhs $op $type))
              ($tests (if (== $rhs $type) $pairs $shift))
              ($right (if (== $rhs "usize") "size_t" $ctype))
              ($rows (map-atom $tests $test (ops:check $op $kind $limit $right $test)))
              ($text (str:join "\n" $rows)))
         ((+ $total (size-atom $rows)) (append $blocks ($text)))))))

; Two indexes lie inside this slice. Both rejected writes must leave
; all four underlying cells unchanged.
(= (ops:memory $i)
   (let* (($index (repr $i))
          ($read (str:join "" ("operations_read((cesta_read_u32_span){data+1,2}," $index ")")))
          ($write (str:join "" ("operations_write((cesta_write_u32_span){data+1,2}," $index ",23)")))
          ($initial (4 8 15 16))
          ($checks (if (< $i 2)
                     (str:join "" ("if(setjmp(failure)){return 4;}if(" $read "!="
                                  (repr (index-atom $initial (+ $i 1))) "){return 5;}\n" $write ";"))
                     (str:join "" ("if(!setjmp(failure)){(void)" $read ";return 6;}\n"
                                   "if(!setjmp(failure)){" $write ";return 7;}"))))
          ($cells (map-atom (list:range 4) $j
                   (let $expected (if (and (< $i 2) (== $j (+ $i 1))) 23 (index-atom $initial $j))
                     (format-args "data[{}]!={}" ($j $expected))))))
     (str:join "" ("{uint32_t data[4]={4,8,15,16};\n" $checks "\nif("
                   (str:join "||" $cells) "){return 8;}checks+=2;}"))))

(= (ops:host)
   (let* (($header ("#include \"operations.h\"" "#include <setjmp.h>" "#include <stdio.h>"
                    "static jmp_buf failure;" "void operations_failure(void){longjmp(failure,1);}"
                    "int main(void){static unsigned checks=0;"))
          (($count $parts) (foldl-atom (ops:types) (0 $header) ($total $sections) $kind
                          (let ($n $body) (ops:cases $kind) ((+ $total $n) (append $sections $body)))))
          ($memory (map-atom (list:range 4) $i (ops:memory $i)))
          ($n (+ $count (* 2 (size-atom $memory))))
          ($_count (ct:require (== $n 2475) (MissingPrimitiveTests $n)))
          ($last (str:join "" ("printf(\"%u primitive executions\\n\",checks);return checks==" (repr $n) "?0:9;}")))
          ($lines (append $parts (append $memory ($last "")))))
     ($n (str:join "\n" $lines))))

(= (ops:build $source $host $cc $san $count)
   (let* (($extra (if $san (append (ck:sanitize) ("-fno-pie" "-no-pie")) ()))
          ($binary (ct:file (str:concat $cc (if $san "-san" "-plain"))))
          ($flags ($cc "-std=c11" "-O1" "-Wall" "-Wextra" "-Werror"))
          ($_cc (ct:run (append $flags (append $extra ($source $host "-o" $binary))) 0))
          (($out $_error) (ct:run-options ($binary) (ck:sanitizer-env) 0)))
     (ct:require (== $out (format-args "{} primitive executions\n" ($count)))
                 (WrongExecutionCount $cc $san $out))))

(= (ops:main)
   (let* (($source (ck:save "operations.cesta" (ops:forms)))
          (($n $driver) (ops:host))
          ($host (ck:save "host.c" $driver))
          ($export (ct:file "operations.c"))
          ($_header (ck:output $source "header" "operations.h"))
          ($_c (ct:run ((ct:cesta) "export-c" $source "-o" $export) 0))
          ($runs (map-atom ("gcc" "clang") $cc (map-atom (false true) $san (ops:build $export $host $cc $san $n))))
          ($_both (ct:require (== $runs ((true true) (true true))) (MissingScalarBuilds $runs))))
     (Passed (format-args "{} scalar and memory cases matched MeTTa arithmetic on GCC and Clang with and without sanitizers." ($n)))))

!(ct:begin "checked-operations")
!(ct:check (collapse (ops:main)))
