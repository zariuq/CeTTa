; Exercise each declared GNU extension through parsing, type probes,
; presentation conversions and native code generation.
!(import! &self "cesta_test.metta")

(= (gnu:heads)
   ("GNUIdent" "GNUAttributeSpecifiers" "GNUAttributedLabelDeclaration"
    "GNUCaseDeclaration" "GNUCaseRangeDeclaration" "GNUDefaultDeclaration" "GNUAttributeStatement"))

(= (gnu:head $text $name)
   (let $prefix (str:concat "(c:" $name)
     (ct:require (or (ct:contains $text (str:concat $prefix " "))
                     (ct:contains $text (str:concat $prefix ")"))) (MissingTree $name))))

(= (gnu:compile $cc $source $object)
   (ct:run ($cc "-std=gnu11" "-w" "-O2" "-g0" "-c" $source "-o" $object) 0))

(= (gnu:original $cc)
   (ct:file (str:concat $cc ".o")))

(= (gnu:probe $cc $native)
   (let* (($dialect (str:concat "--dialect=" $cc))
          ($probes (ct:file "probes.c"))
          ($_types (ct:run ((ct:cesta) "types" $dialect $native) 0))
          (($body $_err) (ct:run ((ct:cesta) "probe" $dialect $native) 0))
          ($_file (ct:write $probes $body))
          ($_tested (ct:run ($cc "-std=gnu11" "-w" "-fsyntax-only" $probes) 0))
          ($_object (gnu:compile $cc $native (gnu:original $cc))))
     2))

(= (gnu:compare $cc $directory $printed)
   (let* (($object (format-args "{}/{}.o" ($directory $cc)))
          ($_compile (gnu:compile $cc $printed $object)))
     (ct:same-bytes (gnu:original $cc) $object)))

(= (gnu:view $view $compilers $native $ast)
   (let* (($cesta (ct:cesta))
          ($directory (ct:file (ct:replace $view "/" "-")))
          ($_dir (ct:mkdir $directory))
          ($document (ct:file "program.cesta"))
          ($printed (str:concat $directory "/unit.c"))
          (($wire $_view) (ct:run ($cesta "view" "--as" $view $native) 0))
          ($_document (ct:write $document $wire))
          (($code $_out) (ct:run ($cesta "write" $document) 0))
          ($_source (ct:write $printed $code))
          (($again $_read) (ct:run ($cesta "read" $printed) 0))
          ($_tree (ct:require (== $again $ast) (ChangedAST $view)))
          ($checks (map-atom $compilers $cc (gnu:compare $cc $directory $printed))))
     (+ 1 (size-atom $checks))))

; GCC diagnoses several of these restrictions only during code generation.
(= (gnu:builtins)
   (("return __builtin_frame_address(x);" nonzero nonzero)
    ("__builtin_prefetch(p,x); return p;" nonzero nonzero)
    ("__builtin_prefetch(p,0,1.0); return p;" nonzero nonzero)
    ("return __builtin_frame_address(0);" 0 0)
    ("return __builtin_frame_address(-1);" 0 nonzero)
    ("__builtin_prefetch(p,0,4); return p;" 0 nonzero)
    ("__builtin_prefetch(p,0,1,2); return p;" 0 nonzero)))

(= (gnu:verdict $cc $file $wanted)
   (let* (($object (ct:file "builtin.o"))
          ($dialect (str:concat "--dialect=" $cc))
          ($_native (ct:run ($cc "-std=gnu11" "-w" "-O0" "-c" $file "-o" $object) $wanted)))
     (ct:run ((ct:cesta) "types" $dialect $file) $wanted)))

(= (gnu:builtin $file ($body $gcc $clang))
   (let* (($code (str:join "" ("void *f(void *p, int x){" $body "}\n")))
          ($_source (ct:write $file $code))
          ($_gcc (gnu:verdict "gcc" $file $gcc))
          ($_clang (gnu:verdict "clang" $file $clang)))
     2))

; Check the conversion record's full field shape as well as the kind and
; width. A line with missing positions must never count as a store.
(= (gnu:store $row)
   (case (str:split " " $row)
     ((("" "(conversion" $a $b "narrowing" $c $d "(store-bits" "3))")
       (foldl-atom ($a $b $c $d) true $ok $s
         (and $ok (and (not (== $s "")) (str:is-all-in digit $s)))))
      ($_ false))))

(= (gnu:bits $file $compilers)
   (let* (($code (str:join "" (
              "struct Bits { unsigned x:3; }; "
              "struct Bits f(unsigned n){ struct Bits a={n}; struct Bits b={.x={n}}; "
              "a.x=n; a.x+=n; struct Bits c={7}; struct Bits d={8}; "
              "return (struct Bits){.x=n}; }\n")))
          ($_file (ct:write $file $code))
          ($_compilers (map-atom $compilers $cc (ct:run ($cc "-std=gnu11" "-w" "-fsyntax-only" $file) 0)))
          (($census $_err) (ct:run ((ct:cesta) "census" $file) 0))
          ($rows (filter-atom (str:split "\n" $census) $line
                   (and (str:starts-with $line " (conversion ") (str:ends-with $line "(store-bits 3))"))))
          ($_count (ct:require (== (size-atom $rows) 6) (BitFieldStores $rows)))
          ($_shape (map-atom $rows $row (ct:require (gnu:store $row) (InvalidStore $row)))))
     2))

(= (gnu:main)
   (let* (($ccs ("gcc" "clang"))
          ($views ("ast/1" "compact-c/1" "compact-c/2" "cmera-style/1"))
          ($native (ct:file "native/unit.c"))
          ($file (ct:file "builtin.c"))
          ($_dir (ct:mkdir (ct:file "native")))
          ($_copy (ct:write $native (ct:read (ct:source "tests/semantics/gnu_extensions.c"))))
          (($ast $_read) (ct:run ((ct:cesta) "read" $native) 0))
          ($nodes (map-atom (gnu:heads) $name (gnu:head $ast $name)))
          ($probes (foldl-atom $ccs (size-atom $nodes) $n $cc (+ $n (gnu:probe $cc $native))))
          ($forms (foldl-atom $views $probes $n $v (+ $n (gnu:view $v $ccs $native $ast))))
          ($calls (foldl-atom (gnu:builtins) $forms $n $test (+ $n (gnu:builtin $file $test))))
          ($count (+ $calls (gnu:bits $file $ccs)))
          ($_all (ct:require (== $count 39) (MissingExtensionCases $count))))
     (Passed (format-args "{} GNU extension controls passed for trees, types, native objects and compiler refusals." ($count)))))

!(ct:begin "gnu-extensions")
!(ct:check (collapse (gnu:main)))
