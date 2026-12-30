; These examples lose meaning if the reader drops grouping, binding
; distinctions or source order before selecting a surface presentation.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "presentation_cases.metta")

(= (distinction:inputs)
   (("anonymous_group" "struct{unsigned value;}a,b;void assign(void){a=b;}\n"
      (("StructDefinition" 1) ("Declaration" 1)))
    ("prototype_distinction" "int f();int g(void);\n"
      (("OldFunctionDeclarator" 1) ("FunctionDeclarator" 1)))
    ("old_definition" "int sum(a,b)int a;int b;{return a+b;}\n"
      (("OldFunctionDeclarator" 1) ("NamedParameter" 0)))
    ("specifier_order" "const static unsigned a=1;static const unsigned b=2;\n" ())
    ("attribute_placement" "unsigned a __attribute__((unused)),b __attribute__((aligned(16)));\n"
      (("Declaration" 1)))
    ("parameter_shadows_typedef" "typedef int T;int f(int T,int x){return T*x;}\n"
      (("Multiply" 1) ("TypedefType" 0)))
    ("enum_shadows_typedef" "typedef int T;int f(void){enum{T=3};return T*2;}\n"
      (("Multiply" 1) ("TypedefType" 0)))
    ("separate_namespaces" "typedef int T;struct{int T;}s;void f(void){goto T;T:s.T=1;}\n"
      (("Label" 1) ("Goto" 1) ("Member" 1)))
    ("nearest_else" "void f(int x,int y){if(x)if(y)x++;else y++;}\n"
      (("If" 1) ("IfElse" 1)))))

(= (distinction:count $name $tree ($ctor $expected))
   (let* (($head (str:concat "(c:" $ctor))
          ($simple (front:occurrences $tree (str:concat $head ")")))
          ($applied (front:occurrences $tree (str:concat $head " ")))
          ($count (+ $simple $applied))
          ($_same (ct:require (== $count $expected) (ChangedConstructorCount $name $ctor $expected $count))))
     (JsonPair $ctor $count)))

(= (distinction:object $cc $dir $style $source)
   (let $path (fixture:path $dir (format-args "{}-{}.o" ($cc $style)))
     (front:object $cc ("-std=gnu11" "-O3" "-g0") $source $path)))

(= (distinction:style $dir $file $source $tree $objects $style)
   (let* (($key (ct:replace $style "/" "-"))
          ($doc (front:tool ("view" "--std=gnu11" "--as" $style $source)))
          ($input (fixture:save $dir (str:concat $key ".cesta") $doc))
          ($printed (front:write "--std=gnu11" $input))
          ($out (fixture:save (front:child $dir $key) $file $printed))
          ($_tree (front:exact ($file $style) $tree (front:read "--std=gnu11" $out))))
     (map-atom $objects $row
       (let ($cc $before) $row
         (ct:same-bytes $before (distinction:object $cc $dir $key $out))))))

(= (distinction:case ($name $text $counts))
   (let* (($dir (fixture:dir $name))
          ($file (str:concat $name ".c"))
          ($source (fixture:save (front:child $dir "native") $file $text))
          ($tree (front:read "--std=gnu11" $source))
          ($observed (map-atom $counts $pair (distinction:count $name $tree $pair)))
          ($compilers ("gcc" "clang"))
          ($objects (map-atom $compilers $cc
                       (let $obj (distinction:object $cc $dir "native" $source) ($cc $obj))))
          ($styles ("ast/1" "compact-c/1" "compact-c/2" "cmera-style/1"))
          ($done (map-atom $styles $key (distinction:style $dir $file $source $tree $objects $key)))
          ($_checked (ct:require (== $done ((true true) (true true) (true true) (true true)))
                                 (MissingPresentationChecks $name $done))))
     (JsonObject ((JsonPair "case" $name) (JsonPair "intended_constructor_counts" (JsonObject $observed))
                  (JsonPair "exact_presentations" 4) (JsonPair "matching_compilers" (JsonArray $compilers))))))

(= (distinction:negative ($name $text $near))
   (let* (($tool (ct:cesta))
          ($file (fixture:save (ct:work) (str:concat $name ".c") $text))
          ($pos (str:find-index $near $text))
          ($_found (ct:require (>= $pos 0) (NoSourceMarker $name)))
          (($_out $err) (ct:run ($tool "read" "--std=gnu11" $file) 1))
          ($_location (ct:require (ct:contains $err (format-args ": byte {}: " ($pos))) (WrongLocation $err)))
          ($_refused (front:both-syntax $file "-std=gnu11" 1)))
     (JsonObject ((JsonPair "case" $name) (JsonPair "byte" $pos) (JsonPair "both_compilers_reject" true)))))

(= (distinction:suite)
   (let* (($rows (map-atom (distinction:inputs) $row (distinction:case $row)))
          ($split (fixture:save (ct:work) "anonymous-separated-negative.c"
                   "struct{unsigned value;}a;struct{unsigned value;}b;void assign(void){a=b;}\n"))
          ($_negative (front:both-syntax $split "-std=gnu11" 1))
          ($invalid (("missing_range_end" "int a[4] = {[0 ... ] = 7};\n" "] = 7")
                     ("missing_conditional" "int f(int x){return x ?: ;}\n" ";}")
                     ("missing_range_start" "int a[4] = {[ ... 3] = 7};\n" "...")))
          ($errors (map-atom $invalid $row (distinction:negative $row)))
          ($_count (ct:require (and (== (size-atom $rows) 9) (== (size-atom $errors) 3)) MissingCases))
          ($summary (JsonObject ((JsonPair "distinctions" (JsonArray $rows))
                       (JsonPair "anonymous_type_negative" true) (JsonPair "GNU_diagnostic_positions" (JsonArray $errors)))))
          ($_report (ct:summary "presentation-semantics/summary.json" $summary)))
     (Passed "Cesta preserved nine distinctions under four presentations, rejected split anonymous types and located three GNU errors")))

!(ct:begin "presentation-semantics")
!(ct:check (collapse (distinction:suite)))
