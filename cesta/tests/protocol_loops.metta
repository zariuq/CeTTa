; A hook overwrites the live budget. The compiled countdown must retain
; the value observed on entry, including under nested Continue operations.
!(import! &self "protocol_semantics.metta")
!(ct:begin "protocol-loops")

(= (wait:helpers)
   (str:join "\n"
     (""
      "#include <stdbool.h>"
      "#include <stdint.h>"
      "#include <stdio.h>"
      "#include <stdlib.h>"
      "typedef struct WaitContext {"
      "    uint64_t budget;"
      "    unsigned bits, used;"
      "    uint64_t world;"
      "    char trace[4096];"
      "    size_t len;"
      "    bool owned, complete;"
      "} WaitContext;"
      "static bool event(WaitContext *s, const char *name, bool boolean) {"
      "    unsigned reply = boolean ? (s->bits >> s->used++) & 1u : 2;"
      "    for (const unsigned char *p=(const unsigned char *)name; *p; ++p) s->world=s->world*33+*p;"
      "    s->world=s->world*33+reply;"
      "    int n=snprintf(s->trace+s->len,sizeof(s->trace)-s->len,\"%s%s:%u\",s->len?\" \":\"\",name,reply);"
      "    if (n<0 || (size_t)n>=sizeof(s->trace)-s->len) abort();"
      "    s->len+=(size_t)n;"
      "    return reply!=0;"
      "}"
      "static bool wait_acquire(WaitContext *s) { s->owned=event(s,\"wait_acquire\",true); return s->owned; }"
      "static bool wait_ready(WaitContext *s) { s->complete=event(s,\"wait_ready\",true); return s->complete; }"
      "static bool wait_failed(WaitContext *s) { return event(s,\"wait_failed\",true); }"
      "static bool wait_yield(WaitContext *s) { s->budget=0; return event(s,\"wait_yield\",true); }"
      "static void wait_release(WaitContext *s) { s->owned=false; (void)event(s,\"wait_release\",false); }"
      "static void wait_transfer(WaitContext *s) { s->owned=false; (void)event(s,\"wait_transfer\",false); }"
      "bool wait_owned(WaitContext *s) { return s->owned; }"
      "bool wait_complete(WaitContext *s) { return s->complete; }"
      "")))
(= (wait:override)
   (str:join "\n"
     (""
      "static _Noreturn void checked_failure(void) { exit(77); }"
      "#define wait_run_CHECK_FAILURE(ctx, kind, id, expected) checked_failure()"
      "")))
(= (wait:main)
   (str:join "\n"
     (""
      "int main(int argc,char **argv) {"
      "    if(argc!=3) return 2;"
      "    WaitContext s={.bits=(unsigned)strtoul(argv[1],NULL,10),.budget=strtoull(argv[2],NULL,10),.world=17};"
      "    unsigned result=wait_run(&s);"
      "    printf(\"%u %u %llu %s\\n\",result,s.used,(unsigned long long)s.world,s.trace);"
      "    return 0;"
      "}"
      "")))
(= (wait:host $header $checked $override)
   (str:join "" ((wait:helpers)
                 (if $checked "#define wait_run_CHECKED 1\n" "")
                 (if $override (wait:override) "")
                 (pt:include $header) "\n" (wait:main))))

(= (wait:traces $data $budgets $replies)
   (foldl-atom $budgets () $rows $b
     (append $rows (map-atom $replies $i
       ((str:number->string $i) (str:number->string $b) (pt:trace $data $i $b))))))

(= (wait:build $header $cc ($checked $override) $traces)
   (let* (($source (ct:file "wait.c")) ($exe (ct:file "wait"))
          ($_write (ct:write $source (wait:host $header $checked $override)))
          ($_compile (ct:run (cons-atom $cc (append (pt:flags) ("-O2" $source "-o" $exe))) 0)))
     (foldl-atom $traces 0 $n $row
       (let* ((($bits $budget $expected) $row)
              (($actual $_err) (ct:run ($exe $bits $budget) 0))
              ($_same (ct:require (== $actual (str:concat $expected "\n"))
                                   (Trace $cc $checked $override $bits $budget $actual $expected))))
          (+ $n 1)))))

(= (wait:matrix $file $modes $traces)
   (foldl-atom ("gcc" "clang") 0 $n $cc
     (foldl-atom $modes $n $count $pair (+ $count (wait:build $file $cc $pair $traces)))))

(= (wait:nested $name $data)
   (let* (($old (pt:get $data (6 1 2)))
          ($loop (Loop 2 (Loop 3 (index-atom $old 2) (Continue)) (index-atom $old 3)))
          ($nested (pt:set $data (6 1 2) $loop))
          ($path (pt:write "nested" $name $nested))
          ($_export (pt:export $path (ct:file "nested.h")))
          ($rows (wait:traces $nested (4) (1 3 5 9 17 65 4097 65537))))
     (wait:matrix "nested.h" ((false false) (true false)) $rows)))

(= (wait:refusals $name $data)
   (let* (($leak (Acquire request
                         (Loop 1 (Release request (Continue)) (Release request (Return done)))
                         (Return resource_failure)))
          ($invalid (("outside" (Continue))
                     ("overflow" (Loop 18446744073709551616 (Continue) (Return done)))
                     ("negative" (Loop -1 (Continue) (Return done)))
                     ("leaked-owner" $leak)
                     ("decline-after-wait" (Loop 0 (Continue) (Return declined)))))
          ($n (foldl-atom $invalid 0 $num $entry
                (let* ((($label $body) $entry)
                       ($_bad (ct:run (pt:mutant $name $label $data (pt:set $data (6 1) $body)) nonzero)))
                  (+ 1 $num))))
          ; Keep the leading zero as written. A numeric atom would lose it.
          ($p (pt:set $data (6 1) (Loop CountHere (Continue) (Return done))))
          ($file (ct:file "leading-zero.module"))
          ($_leading (ct:write $file (ct:replace-once (pt:module $name $p) "CountHere" "01")))
          ($_rejected (ct:run (pt:check $file) nonzero)))
     (+ $n 1)))
(= (wait:types)
   (foldl-atom ("unsigned" "double" "volatile uint64_t") 0 $n $type
     (let* (($source (ct:file "wrong.c"))
            ($bad (ct:replace-once (wait:host "wait.h" false false) "uint64_t budget;"
                                   (str:concat $type " budget;")))
            ($_write (ct:write $source $bad))
            ($_rejected (ct:run ("gcc" "-std=c11" "-c" $source "-o" (ct:file "wrong.o")) nonzero)))
       (+ $n 1))))
(= (wait:large $name $data)
   (let* (($literal (pt:set $data (6 1 2 1) 18446744073709551615))
          ($source (pt:write "large" $name $literal))
          ($header (ct:file "large.h"))
          ($_export (pt:export $source $header)))
     (ct:require (< (str:byte-length (ct:read $header)) 20000) LiteralBudgetUnrolled)))

(= (wait:bits $args)
   (case $args
     ((() (list:range 128))
      (($_compiler) (list:range 128))
      (($_compiler --quick) (0 1 3 5 9 17 65 127))
      ($_ (ct:fail (UnknownArguments $args))))))
(= (wait:test)
   (let* ((($name $data) (pt:declaration "Wait"))
          ($bits (wait:bits (system:args)))
          ($_export (ct:run ((ct:cesta) "protocol" "export" (pt:source "Wait") "Protocols" "-o"
                             (ct:file "wait.h") "--plan" (ct:file "wait.plan")) 0))
          ($traces (wait:traces $data (0 1 3) $bits))
          ($runs (wait:matrix "wait.h" ((false false) (true false) (true true)) $traces))
          ($nested (wait:nested $name $data))
          ($invalid (wait:refusals $name $data))
          ($types (wait:types))
          ($_large (wait:large $name $data))
          ($_total (ct:require (== ($runs $nested $invalid $types) ((* 18 (size-atom $bits)) 32 6 3))
                               (Coverage $runs $nested $invalid $types))))
     (Passed (format-args "Protocol loops checked {} bounded traces, {} nested traces, {} invalid declarations and {} invalid member types."
                           ($runs $nested $invalid $types)))))
!(ct:check (collapse (wait:test)))
