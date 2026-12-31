; Check projections against the foreign prototype, then run each
; implementation from both authored spans and exported ordinary C.
!(import! &self "cesta_test.metta")
!(import! &self "diagnostic_test.metta")
!(import! &self "checked_test.metta")
!(import! &self "span_test.metta")

(= (abi:declaration ($e $_c $_value))
   (let* (($read (if (== $e "u8") "read" (span:type $e "read")))
          ($write (if (== $e "u8") "write" (span:type $e "write"))))
     (span:fill (str:join "" (
              "\n          (foreign f_{e} native_{e}\n"
              "            (params (source {read} data) (destination {write} data_len))\n"
              "            (returns usize) (effects)\n"
              "            (obligation \"Reads source[0], writes the final destination element; retains no pointer.\"))\n"
              "          (fn run_{e} (params (source {read}) (destination {write})) (returns usize) (effects)\n"
              "            (body (require (gt (len source) (usize 0)))\n"
              "              (require (gt (len destination) (usize 0)))\n"
              "              (return (call f_{e} source destination))))"))
           (("{e}" $e) ("{read}" $read) ("{write}" $write)))))

(= (abi:prototype ($e $c $_value))
   (format-args "size_t native_{}(const {} *, {} *, size_t);" ($e $c $c)))

(= (abi:implementation ($e $c $_value))
   (str:join "" ((format-args "size_t native_{}(const {} *source, {} *destination, size_t n) " ($e $c $c))
                 "{\n            destination[n-1]=source[0]; return n; }")))

(= (abi:exercise ($e $c $_value))
   (let $suffix (if (== $e "u8") "bytes" (str:concat $e "_span"))
     (span:fill (str:join "" (
             "{ {c} source[1]={1}, destination[3]={0};\n"
             "          if (foreign_calls_run_{e}((cesta_read_{suffix}){source,1},\n"
             "              (cesta_write_{suffix}){destination,3})!=3 || destination[0] || destination[1] || !destination[2]) return 1;\n"
             "        }"))
           (("{e}" $e) ("{c}" $c) ("{suffix}" $suffix)))))

(= (abi:inputs)
   (let* (($types (span:elements))
          ($body (str:join "\n" (map-atom $types $slot (abi:declaration $slot))))
          ($src (ck:save "calls.cesta" (span:module "foreign_calls" "" $body)))
          ($decls (str:join "\n" (map-atom $types $slot (abi:prototype $slot))))
          ($header (ck:save "native.h" (str:join "" (
             "#pragma once\n#include <stddef.h>\n#include <stdint.h>\n#include <stdbool.h>\n" $decls "\n"))))
          ($impls (str:join "\n" (map-atom $types $slot (abi:implementation $slot))))
          ($tests (str:join "\n" (map-atom $types $slot (abi:exercise $slot))))
          ($host (ck:save "provider.c" (str:join "" (
             "#include \"native.h\"\n#include \"calls.h\"\n#include <stdlib.h>\n"
             "void spans_failure(void){abort();}\n" $impls
             "\nint main(void){" $tests "return 0;}\n")))))
     ($src $header $host)))

(= (abi:export $name $source)
   (let* (($export (ct:file (str:concat $name ".c")))
          ($plan (ct:file (str:concat $name ".plan")))
          ($_plan (ct:run ((ct:cesta) "export-c" $source "-o" $export "--plan" $plan) 0))
          ($_header (ck:output $source "header" (str:concat $name ".h"))))
     $export))

(= (abi:contract $source)
   (let* ((($out $_err) (ct:run ((ct:cesta) "checked" "contract" $source) 0))
          ((JsonArray $foreign) (diag:field (diag:object $out) "foreign"))
          ($_six (ct:require (== (size-atom $foreign) 6) (MissingForeignFunctions $foreign))))
     (map-atom $foreign $row
       (let* (((JsonArray $params) (diag:field $row "params"))
              ($shown (map-atom $params $p (diag:field $p "projection"))))
         (ct:require (== $shown ("data" "data_len")) (ProjectionMismatch $row))))))

(= (abi:call $cc $san $native (Inputs $name $source $export $host $include $objects))
   (let* (($flags ("-std=c11" "-O2" "-Wall" "-Wextra" "-Werror" "-I" (ct:work) "-include" $include))
          ($extra (if $san ("-fsanitize=address,undefined" "-fno-pie" "-no-pie") ()))
          ($driver (if $native ($cc) ((ct:cesta) "cc" "--cc" $cc)))
          ($unit (if $native $export $source))
          ($out (ct:file (format-args "{}-{}-{}-{}" ($name $cc $san $native))))
          ($inputs (append ($unit $host) (append $objects ("-o" $out))))
          ($_build (ct:run (append $driver (append $flags (append $extra $inputs))) 0))
          ($_run (ct:run-options ($out) (ck:sanitizer-env) 0)))
     1))

(= (abi:builds $cc $inputs)
   (foldl-atom (false true) 0 $n $san
     (foldl-atom (false true) $n $count $native (+ $count (abi:call $cc $san $native $inputs)))))

(= (abi:drift $cc $source $native)
   (let* (($wrong (ck:save "wrong-projection.cesta" (ct:replace-once (ct:read $source)
                          "(destination (span u32 write) data_len)" "(destination (span u32 write) data)")))
          ($drift (ck:save "drift.h" (ct:replace-once (ct:read $native)
                          "native_u32(const uint32_t *" "native_u32(const uint16_t *")))
          ($heads ((ct:cesta) "cc" "--cc" $cc "-std=c11" "-include"))
          ($_projection (ct:run (append $heads ($native "-fsyntax-only" $wrong)) nonzero)))
     (ct:run (append $heads ($drift "-fsyntax-only" $source)) nonzero)))

(= (abi:changes)
   (("scalar" "(source (span u32 read) data)" "(source u32 data)")
    ("owned" "(source (span u32 read) data)" "(source (span u32 own) data)")
    ("unknown" "(source (span u32 read) data)" "(source (span u32 read) raw)")
    ("defined" "(fn run_u32 (params (source (span u32 read))" "(fn run_u32 (params (source (span u32 read) data)")))

(= (abi:refusals $source $export)
   (let* (($cesta (ct:cesta))
          ($text (ct:read $source))
          ($_bad (map-atom (abi:changes) ($name $old $new)
                   (let $file (ck:save (str:concat $name ".cesta") (ct:replace-once $text $old $new))
                     (ct:run ($cesta "checked" "check" $file) nonzero))))
          ($default (ck:save "default.cesta" (ct:replace $text " data_len)" ")")))
          (($ordinary $_err) (ct:run ($cesta "export-c" $default) 0))
          ($_abi (ct:require (== $ordinary (ct:read $export)) "default projection changed the ABI"))
          ($alias (ck:save "alias.cesta" (span:document (str:join "" (
             "(foreign f f_native (params (a (span u32 read) data) (b (span u32 write) data))\n"
             "  (returns unit) (effects) (obligation \"Reads a and writes b; retains no pointer.\"))\n"
             "(fn bad (params (a (span u32 write))) (returns unit) (effects)\n"
             "  (body (call f a a) (return)))"))))))
     (ct:run ($cesta "checked" "check" $alias) nonzero)))

(= (abi:compiler $cc $source $export $host $header)
   (let* (($runs (abi:builds $cc (Inputs "native" $source $export $host $header ())))
          ($_drift (abi:drift $cc $source $header)))
     (* 6 $runs)))

(= (abi:leaf-compiler $cc $source $export $host $dir)
   (let* (($asm (str:concat $dir "/flat_fire.S"))
          ($include (str:concat $dir "/flat_fire.h"))
          ($leaf (ct:file (format-args "flat_fire-{}.o" ($cc))))
          ($_asm (ct:run ($cc "-c" $asm "-o" $leaf) 0)))
     (* 3 (abi:builds $cc (Inputs "leaf" $source $export $host $include ($leaf))))))

(= (abi:leaf $directory)
   (let* (($dir (fs:canonical-path $directory))
          ($body (str:trim-chars "\n" "right" (ct:read (ck:fixture "leaf_call.cesta.inc"))))
          ($source (ck:save "leaf_call.cesta" (span:module "leaf_call" "" $body)))
          ($host (ck:copy "leaf_host.c"))
          ($export (abi:export "leaf_call" $source))
          ($n (foldl-atom ("gcc" "clang") 0 $count $cc
               (+ $count (abi:leaf-compiler $cc $source $export $host $dir))))
          ($_all (ct:require (== $n 24) (MissingAssemblyCalls $n))))
     " The external assembly and header passed 24 additional calls."))

(= (abi:main)
   (let* ((($source $header $host) (abi:inputs))
          ($export (abi:export "calls" $source))
          ($_contract (abi:contract $source))
          ($runs (foldl-atom ("gcc" "clang") 0 $n $cc (+ $n (abi:compiler $cc $source $export $host $header))))
          ($_all (ct:require (== $runs 48) (MissingRuntimeCalls $runs)))
          ($_bad (abi:refusals $source $export))
          ($args (map-atom (cdr-atom (system:args)) $arg (str:concat $arg "")))
          ($extra (case $args ((() "") (("--flat-fire" $dir) (abi:leaf $dir))
                              ($_ (ct:fail (UnknownForeignOption $args)))))))
     (Passed (str:concat "48 foreign span calls, five source refusals, four prototype checks and default projection passed." $extra))))

!(ct:begin "checked-foreign-abi")
!(ct:check (collapse (abi:main)))
