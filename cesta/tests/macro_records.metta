; Native worklist, value, cursor and receiver declarations. This suite
; compares machine instructions and exercises the generated programs.
!(import! &self "cesta_test.metta")
!(import! &self "native_cases.metta")
!(import! &self "macro_record_cases.metta")

(= (record:policy)
   "
static unsigned allocations, fail_next;
static void *policy(void *old, size_t bytes) {
  ++allocations;
  if (fail_next) { fail_next=0; return NULL; }
  return realloc(old,bytes);
}
int main(void) {
  Ints ints={0}; Words words={0};
  fail_next=1;
  if (push_int(&ints,7,policy) || ints.data || ints.len || ints.cap) return 1;
  for (int i=0;i<1024;++i) if (!push_int(&ints,i,policy)) return 2;
  for (int i=0;i<1024;++i) if (ints.data[i]!=i) return 3;
  size_t cap=ints.cap; int *saved=ints.data;
  fail_next=1;
  if (push_int(&ints,99,policy) || ints.data!=saved || ints.cap!=cap || ints.len!=1024) return 4;
  for (int i=0;i<1024;++i) if (ints.data[i]!=i) return 5;
  if (!push_word(&words,123u,policy) || words.data[0]!=123u) return 6;
  /* A caller-provided arena with spare capacity never needs a resize hook. */
  int arena[2]={4,0}; Ints fixed={arena,1,2};
  if (!push_int(&fixed,8,NULL) || arena[1]!=8 || push_int(&fixed,9,NULL)) return 7;
  /* Overflow is rejected before allocation or inspecting the claimed storage. */
  Ints huge={saved,(size_t)-1,(size_t)-1}; unsigned before=allocations;
  if (push_int(&huge,1,policy) || allocations!=before || huge.len!=(size_t)-1) return 8;
  Ints bad={NULL,0,1};
  if (push_int(&bad,1,policy) || bad.data || bad.len || bad.cap!=1) return 9;
  free(ints.data);free(words.data);return 0;
}
")

(= (record:list-route $cc $opt $source $export)
   (let* (($direct (record:text $cc "worklists" $opt $source direct))
          ($plain (record:text $cc "worklists" $opt $export plain))
          ($_same (record:same-text $direct $plain)))
     (record:run $cc "worklists" $export $opt)))

(= (record:list-compiler $cc $source $export)
   (let $_checked (map-atom ("-O0" "-O2") $opt (record:list-route $cc $opt $source $export))
     (record:run $cc "worklists" $export sanitizer)))

(= (record:worklists $module)
   (let* (($forms (str:join " "
                    ("(include <stddef.h>) (include <stdlib.h>)" (fixture:use $module "Worklists")
                     "(worklist int size_t Ints push_int) (worklist unsigned size_t Words push_word)"
                     (record:host (record:policy)))))
          ($source (fixture:save (ct:work) "worklists.cesta" (fixture:document $forms)))
          ($export (record:export "worklists" $source))
          ($plan (ct:read (ct:file "worklists.plan")))
          ($_position (ct:require (ct:contains $plan "(position declarations)") (MissingDeclarationFamily $source))))
     (map-atom ("gcc" "clang") $cc (record:list-compiler $cc $source $export))))

(= (record:edits)
   (("absent_owner" "(Local value \"member\" tag)" "(Local value \"member\" missing)" all)
    ("wrong_owner" "(Local value \"member\" tag)" "(Local value \"member\" other) (Local other \"tag\")" all)
    ("missing_member" "(List (TypeArgument element) (LocalRef \"member\" value))"
                      "(List (TypeArgument element) unrelated)" all)
    ("value_argument" "(Arg element (CType void) \"syntax\" (Evaluation \"syntax\"))"
                      "(Arg element (CType int) \"value\" (Evaluation \"once\"))" all)
    ("bad_export" "(Export name)" "(Export element)" all)
    ("opaque_body" "(Template (unit" "(Template (unit (native \"int hidden;\")" all)))

(= (record:bad-shape $module ($name $forms))
   (let* (($doc (str:join " " ("(include <stddef.h>) (include <stdlib.h>)" (fixture:use $module "Values") $forms)))
          ($source (fixture:save (ct:work) (str:concat $name ".cesta") (fixture:document $doc))))
     (record:bad-export $name $source)))

(= (record:values)
   (let* (($module (ct:source "tests/modules/RecordFamilies.module"))
          ($tool (ct:cesta))
          ($_baseline (ct:run ($tool "check-macros" $module "Values") 0))
          ($text (ct:read $module))
          ($mutants (map-atom (record:edits) $edit (record:mutate "Values" $text $edit)))
          ($forms (("colliding_exports" "(value-box int Collision Collision)")
                   ("wrong_name" "(value-box int (call foo) getter)")
                   ("wrong_element" "(value-box (native \"int\") Box getter)")))
          ($rejected (map-atom $forms $row (record:bad-shape $module $row))))
     (ct:require (and (== (size-atom $mutants) 6) (== $rejected (true true true))) (MissingValueControls $mutants))))

(= (record:wrong-receiver $module ($name $forms))
   (let* (($prefix (str:concat "receiver-" $name))
          ($source (record:source $prefix $module "Receivers" $forms
                    "typedef struct Other { int value; } Other;\n" "int main(void){return 0;}\n" none))
          ($export (record:export $prefix $source))
          ($lines (str:split "\n" (ct:read $export)))
          ($remaining (filter-atom $lines $line (not (ct:contains $line (record:owner)))))
          ($_guard (ct:require (== (- (size-atom $lines) (size-atom $remaining)) 1) (MissingGuard $export)))
          ($plain (fixture:save (ct:work) (str:concat $prefix "-unguarded.c") (str:join "\n" $remaining)))
          ($flags (append (record:flags) ("-Wno-unused-function" "-fsyntax-only"))))
     ; Without the assertion, the native compilers accept the unrelated record.
     (map-atom ("gcc" "clang") $cc
       (let* (($cmd (cons-atom $cc $flags))
              ($_denied (ct:refuse (append $cmd ($export)) (record:owner))))
         (ct:run (append $cmd ($plain)) 0)))))

(= (record:receivers)
   (let* (($module (ct:source "tests/modules/RecordReceivers.module"))
          ($tool (ct:cesta))
          ($_valid (ct:run ($tool "check-macros" $module "Receivers") 0))
          ($forms "(peek int Box Box get_box) (peek-pointer int Slot Slot slot_ref)")
          ($host "int main(void){Box b={7};Slot s={9};return get_box(&b)+*slot_ref(&s)!=16;}\n")
          ($source (record:source "receivers" $module "Receivers" $forms "" $host none))
          ($out (record:export "receivers" $source))
          ($_count (record:guard $out 2))
          ($_ran (map-atom ("gcc" "clang") $cc (record:run $cc "receivers" $out "-O2")))
          ($attempts (("fn" "(peek int Other Box get_box)")
                      ("fn_shape" "(peek-pointer int Other Slot slot_ref)"))))
     (map-atom $attempts $row (record:wrong-receiver $module $row))))

(= (record:suite)
   (let* (($module (ct:source "macros/Records.module"))
          ($_lists (record:worklists $module))
          ($_values (record:values))
          ($_read (cursor:test $module))
          ($_state (state-cursor:test $module))
          ($_owners (record:receivers)))
     (Passed "Cesta record families passed allocation policies, read and state cursors, receiver guards, native code identity and sanitizer checks")))

!(ct:begin "macro-records")
!(ct:check (collapse (record:suite)))
