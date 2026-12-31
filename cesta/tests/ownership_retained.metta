; Cesta checks the client and the contracts. Compile the native providers
; separately, then exercise the actual lexer and a prepared-program client.
!(import! &self "ownership_link_test.metta")
!(ct:begin "ownership-retained")

(= (retained:path $file) (record:file (str:concat "retained/" $file)))
(= (retained:read $file) (ct:read (retained:path $file)))
(= (retained:interface) (ct:read (ct:source "ownership/cesta.h.ownership")))
(= (retained:install $text) (ct:write (ct:file "cesta.h.ownership") $text))
; Check the authored functions. Compiler-specific inline definitions in
; the system headers included by cesta.h belong to other units.
(= (retained:source $name $body $rules)
   (let* (($path (ct:file (str:concat $name ".cesta")))
          ($unit (ct:replace-once (ow:document $body $rules) "(check-all)" "(check-unit)"))
          ($_save (ct:write $path $unit)))
     $path))
(= (retained:includes)
   ((str:concat "-I" (ct:work)) (str:concat "-I" (ct:source "src")) (str:concat "-I" (retained:path ""))))
(= (retained:export $cc $src $dest $plan)
   (append (ow:export $src $cc $dest $plan) (cons-atom "--" (retained:includes))))
(= (retained:compile $cc $source $base)
   (let* (($file (str:concat $base ".contracts"))
          ($args (append (ow:driver $cc) ("--contracts" $file "-std=c11" "-O2")))
          ($flags (append $args (retained:includes)))
          ($_compile (ct:run (append $flags ("-c" $source "-o" (str:concat $base ".o"))) 0)))
     $file))
(= (retained:host $cc $name $export)
   (let* (($extra (if (== $name "lexer")
                    ((ct:source "src/base.c") (ct:source "src/grammar.c") (ct:source "src/dfa.c")) ()))
          ($units (append ($export (retained:path (str:concat $name "-host.c"))) $extra))
          ($flags (append (ow:strict) (retained:includes)))
          ($san ("-O1" "-fsanitize=address,undefined" "-fno-sanitize-recover=all" "-fno-pie" "-no-pie"))
          ($exe (ct:file (str:join "-" ($cc $name "test"))))
          ($args (append (cons-atom $cc $flags) (append $san $units)))
          ($_build (ct:run (append $args ("-o" $exe)) 0)))
     (ct:run-options ($exe) (record:opts) 0)))
(= (retained:inspect $name $plan)
   (let* (($data (ow:plan $plan))
          ($_version (ct:require (== (index-atom $data 1) "cesta-ownership/8") (MissingLifetimePlan $name)))
          ($expected (if (== $name "lexer")
                 ("(function inspect " "(function tokenize " "(function transfer_tokens "
                  "(function first_spelling " "(function inspect_slice " "(function relay_slice " "(null-record-result "
                  "(initializes 2)" "(rows 5 (count " "(retains (output 5) (borrow 4))"
                  "(initializes 3)" "(rows 6 (count " "(retains (output 6) (borrow 5))"
                  "(retains (field 0) (inherits 1))" "(retain " "(handoff " "(record-give ")
                 ("(function evaluate " "(function copied_fields " "(function conditional "
                  "(retains result (in 0) (borrow 2))" "(retains result (inherits 0))"
                  "(retains (field 0) (borrow 0) (borrow 1))" "(retain " "(prefix " "(rewind " "(inherit "))))
     (reader:contains (ct:read $plan) $expected ())))

; Link an independent caller to the checked provider, then erase only
; the caller's dependency on the space. The C prototype stays the same.
(= (retained:link $cc $base $provider $api)
   (let* (($body (str:join "\n"
                  ("#include \"program.h\""
                   "int use(Arena *slot, const Expr *body, const Space *space) {"
                   "    Program *p = prepare(slot,body,space); int n = run(p); finish(p); return n;"
                   "}" "")))
          ($contract (str:concat $api
             "(foreign prepare (returns-own programs) (retains (in 0) (borrow 2)) (obligation \"Saves the literal and borrows the space.\"))"))
          ($caller (ow:authored "use" $body $contract))
          ($record (retained:compile $cc $caller (str:concat $base "-use")))
          ($ok (link:check ($provider $record) 0))
          ($_agree (reader:contains $ok ("1 cross-unit calls meet checked definitions") ()))
          ($bad (ct:replace-once $contract "(retains (in 0) (borrow 2))" "(retains (in 0))"))
          ($wrong (ow:authored "missing" $body $bad))
          ($refused (retained:compile $cc $wrong (str:concat $base "-missing")))
          ($_rejected (reader:contains (link:check ($provider $refused) nonzero) ("ownership contract") ())))
      true))

; This caller mentions only CeTokens. Its C layout and all top-level
; signatures remain the same when one nested spelling changes nullability.
(= (retained:token-link $cc $base $provider)
   (let* (($body (str:join "\n"
                   ("#include \"cesta.h\"" "CeTokens transfer_tokens(CeTokens);"
                    "CeTokens relay_tokens(CeTokens v) { return transfer_tokens(v); }" "")))
          ($result "(returns-record ((data) (owns tokens (retains (inherits 0 data)))))")
          ($rules (str:join "" ("(function relay_tokens " $result ") (foreign transfer_tokens " $result
                                " (obligation \"Transfers the token owner and its retained spellings.\"))")))
          ($unit (retained:source "relay" $body $rules))
          ($caller (retained:compile $cc $unit (str:concat $base "-relay")))
          ($_agree (reader:contains (link:check ($provider $caller) 0) ("1 cross-unit calls meet checked definitions") ()))
          ($_change (retained:install (ct:replace-once (retained:interface) "(borrow read nullable)" "(borrow read)")))
          ($changed (retained:compile $cc $unit (str:concat $base "-nonnull")))
          ($_restore (retained:install (retained:interface)))
          ($_refuse (reader:contains (link:check ($provider $changed) nonzero) ("ownership contract") ())))
     true))
; The C types agree even if the caller silently substitutes capacity for
; the length, or expects a non-null slice from an optional result.
(= (retained:slice-link $cc $base)
   (let* (($header "#include \"cesta.h\"\ntypedef struct { const unsigned char *data; size_t len, cap; } Slice;\nSlice spelling(const CeTokens *in);\n")
          ($field "(record Slice (field data (borrow read nullable) (count len)))")
          ($result "(returns-record ((data) (borrow 0 data)))")
          ($code (str:concat $header "Slice spelling(const CeTokens *in){ (void)in; Slice z={0,0,1}; return z; }\n"))
          ($rules (str:join "" ($field "(function spelling " $result ")")))
          ($provider (retained:compile $cc (retained:source "slice" $code $rules) (str:concat $base "-slice")))
          ($use (str:concat $header "size_t use(const CeTokens *in){ Slice v=spelling(in); return v.len; }\n"))
          ($api (str:join "" ($field "(foreign spelling " $result " (obligation \"Borrows an optional spelling.\"))")))
          ($caller (retained:compile $cc (retained:source "client" $use $api) (str:concat $base "-client")))
          ($_agree (reader:contains (link:check ($provider $caller) 0) ("1 cross-unit calls meet checked definitions") ()))
          ($cases (("nonnull" "(borrow read nullable)" "(borrow read)" "whole-viewed 1 read nullable")
                   ("capacity" "(count len)" "(count cap)" "(count "))))
     (foldl-atom $cases true $_ ($name $old $new $why)
       (let* (($bad (retained:source $name $use (ct:replace-once $api $old $new)))
              ($wrong (retained:compile $cc $bad (str:join "-" ($base "slice" $name)))))
         (reader:contains (link:check ($provider $wrong) nonzero) ("ownership contract" $why) ())))))
(= (retained:positive $cc $name $body $rules)
   (let* (($src (retained:source $name $body $rules))
          ($base (ct:file (str:join "-" ($cc $name))))
          ($export (str:concat $base ".c")) ($plan (str:concat $base ".plan"))
          ($_emit (ct:run (retained:export $cc $src $export $plan) 0))
          ($_evidence (retained:inspect $name $plan))
          ($record (retained:compile $cc $src $base))
          ($_compare (app:compare $cc (append (app:flags) (retained:includes)) $export
                                  (retained:path (str:concat $name ".c"))))
          ($_runtime (retained:host $cc $name $export))
          ($_slices (if (== $name "lexer") (retained:slice-link $cc $base) true))
          ($_link (if (== $name "program") (retained:link $cc $base $record (retained:read "program.contracts"))
                       (retained:token-link $cc $base $record))))
     1))

(= (retained:reject $label $body $rules $needle)
   (let* (($source (retained:source $label $body $rules))
          ($argv (retained:export "gcc" $source (ct:file "unexpected.c") (ct:file "unexpected.plan")))
          (($status $_out $err) (ct:status $argv ())))
     (if (and (> $status 0) (and (ct:contains $err "ownership") (ct:contains $err $needle))) 1
         (let $_bad (system:write stderr (format-args "{} expected '{}' but got exit {} with {}\n"
                                      ($label $needle $status $err))) 0))))
(= (retained:mutations $body $rules $rows)
   (foldl-atom $rows 0 $n ($name $where $old $new $why)
     (let* (($text (if (== $where code) (ct:replace-once $body $old $new) $body))
            ($clauses (if (== $where contract) (ct:replace-once $rules $old $new) $rules))
            ($_edit (if (== $where header)
                     (retained:install (ct:replace-once (retained:interface) $old $new))
                     (ct:require (not (== ($text $clauses) ($body $rules))) (IneffectiveMutation $name))))
            ($seen (retained:reject $name $text $clauses $why))
            ($_restore (if (== $where header) (retained:install (retained:interface)) true)))
       (+ $n $seen))))

(= (retained:lexer-errors)
   (("late_spelling" code "CeText spelling = moved.data[i].text;"
       "CeText spelling = moved.data[i].text; ce_tokens_free(&moved);" "cannot transfer a record field while borrowed")
    ("rewrite_source" code "int total = 0;" "bytes[0] = 0; int total = 0;" "overlapping loan")
    ("lose_array" code "CeTokens moved =" "CeText next={bytes,3}; tokenize(grammar,next,&out,&error); CeTokens moved ="
       "overwrite a live owner")
    ("move_twice" code "int total = 0;" "ce_tokens_free(&out); int total = 0;" "moved record field")
    ("invent_count" code "int total = 0;" "++moved.len; int total = 0;" "length cannot be changed")
    ("overwrite_row" code "CeText spelling =" "moved.data[i].symbol=0; CeText spelling =" "array and its borrowed fields are read-only")
    ("dfa_early_release" code "CeText first = out.data[0].text;"
       "CeText first = out.data[0].text; ce_tokens_free(&out);" "cannot transfer a record field while borrowed")
    ("writable_rows" header "(borrow read nullable)" "(borrow write nullable)" "only shared borrowed fields")
    ("ordinary_count" header "(count len retained)" "(count len)" "plain data without references")
    ("no_row_origin" header "(owns tokens (retains (borrow 1 data)))" "(owns tokens)" "must declare the origins")
    ("output_skip" code "return ce_lex" "if (source.len == 0) return 0; return ce_lex" "must be written before every return")
    ("uninitialized" code "return ce_lex" "if (out->len) return 0; return ce_lex" "before complete initialization")
    ("stack_spelling" code "return ce_lex(grammar,source"
       "unsigned char c=65; CeText local={&c,1}; return ce_lex(grammar,local" "escapes its declared retained borrow origins")
    ("empty_element" code "if (value.data) expect_byte" "expect_byte" "element argument requires a non-null")
    ("empty_index" code "if (value.len) result" "result" "non-null branch")
    ("empty_deref" code "if (value.len) result = value.data[0]" "result = *value.data" "non-null branch")
    ("whole_null" code "return *original;" "CeText none={0}; return none;" "whole buffer result must be non-null")
    ("unguarded_handoff" code "if (value.data) {" "{" "must exist")
    ("invented_length" code "CeText empty = {0};" "CeText empty = {.data=0,.len=1};" "known zero when null")
    ("uncoupled_return" code "return empty;" "empty.len=1; return empty;" "known zero when null")
    ("stale_bound" code "if (value.len) result" "value.len=1; if (value.len) result" "non-null branch")
    ("aliased_bound" code "if (value.len) result" "size_t *alias=&value.len; *alias=1; if (value.len) result" "non-null branch")
    ("copied_bound" code "if (value.len) result = value.data[0]"
       "value.len=1; CeText copy=value; if(copy.len)result=copy.data[0]" "non-null branch")
    ("wrong_bound" code "if (value.len) result" "if (input.len) result" "non-null branch")
    ("loop_bound" code "if (value.len) result = value.data[0];"
       "for(int i=0;i<2;++i){ if(value.len)result=value.data[0]; value.len=1; }" "non-null branch")
    ("stale_short_circuit" code "if (value.len) result"
       "if(value.len && ((value=first_spelling(&rows)),1)) result" "non-null branch")
    ("rebound_slice" code "if (value.data) expect_byte(value.data);"
       "if(value.data){value=first_spelling(&rows);expect_byte(value.data);}" "element argument requires a non-null")))

(= (retained:program-errors)
   (("temporary_key" code "compile(key,space)" "compile(source,space)" "escapes its declared retained borrow origins")
    ("missing_key" contract "(retains (in 0) (borrow 2))" "(retains (borrow 2))" "escapes its declared retained borrow origins")
    ("wrong_origin" contract "(retains (in 0) (borrow 2))" "(retains (borrow 1) (borrow 2))"
       "escapes its declared retained borrow origins")
    ("missing_clone" contract "(function duplicate (returns-own programs) (retains (inherits 0)))"
       "(function duplicate (returns-own programs))" "escapes its declared retained borrow origins")
    ("lost_package" contract "(owns programs (retains (borrow 0) (borrow 1)))"
       "(owns programs)" "escapes its declared retained borrow origins")
    ("missing_space" contract "(function forward (returns-own programs) (retains (in 0) (borrow 2)))"
       "(function forward (returns-own programs) (retains (in 0)))" "escapes its declared retained borrow origins")
    ("overwritten_prefix" code "Expr *key =" "reset(saved); Expr *key =" "requires preserving the arena")
    ("wrong_arena" code "rewind_to(saved,alias)" "rewind_to(temporary,alias)" "live mark from the same arena")
    ("false_mark" code "rewind_to(saved,alias)" "Mark fake={0}; rewind_to(saved,&fake)" "live mark from the same arena")
    ("early_rewind" code "reset(temporary);" "rewind_to(saved,base); reset(temporary);" "after the checkpoint")
    ("reset_after_copy" code "finish(first);" "finish(first); reset(saved);" "invalidate a live region")
    ("reset_after_transfer" code "const Mark *mark =" "reset(saved); const Mark *mark =" "invalidate a live region")
    ("close_saved" code "finish(first);" "finish(first); close_arena(saved);" "cannot transfer an owner while it is borrowed")
    ("space_revision" code "finish(first);" "finish(first); advance(&space);" "overlapping loan")
    ("call_parent" code "value += run(call);" "finish(active); value += run(call);" "cannot transfer an owner while it is borrowed")
    ("first_input" code "value += run(call);" "change(&input); value += run(call);" "overlapping loan")
    ("rebound_input" code "call = bind_call(active,&input);\n    value += run(call);\n    finish(call);\n    finish(active);"
       "call = bind_call(active,&input); change(&input); value += run(call); finish(call); finish(active);" "overlapping loan")
    ("copied_input" code "int value = run(program);" "change(&original); int value = run(program);" "overlapping loan")
    ("nested_owner" code "Saved moved = before;" "Saved moved = before; change(&original);" "overlapping loan")
    ("consumed_twice" code "finish(moved.prepared.program);" "finish(moved.prepared.program); finish(before.prepared.program);" "moved")
    ("conditional_live" code "int result = run(maybe);" "change(input); int result = run(maybe);" "overlapping loan")
    ("bad_index" contract "(inherits 0)" "(inherits 9)" "retains expects")
    ("missing_field" contract "(borrow 0 form body)" "(borrow 0 form missing)" "field postcondition member")
    ("empty_retains" contract "(retains (inherits 0))" "(retains)" "at least one borrowed origin")
    ("repeated_origin" contract "(retains (inherits 0))" "(retains (inherits 0) (inherits 0))" "duplicate retained origin")
    ("wrong_carrier" contract "(foreign run " "(foreign run (retains (borrow 0)) " "retains requires an owned result")
    ("consumed_origin" contract "(function transfer (owns 0 programs)" "(function transfer (owns 0 programs) (retains (borrow 0))"
       "cannot name a consumed owner")))

(= (retained:other-errors)
   (("escape" "Program *bad(void){ Expr e={3}; return attempt(&e); }"
        "(function bad (returns-own programs nullable))" "escapes its declared retained borrow origins")
    ("conditional_join" "int bad(Expr *e){ Program *p=attempt(e); if(!p)change(e); change(e); if(p)finish(p); return 0; }"
        "" "overlapping loan")
    ("after_mark" "int bad(Arena *a){ const Mark *m=checkpoint(a); Expr *e=save_expr(a,4); rewind_to(a,m); return e->value; }"
        "" "after the checkpoint")
    ("stale_mark" "int bad(Arena *a){ const Mark *m=checkpoint(a), *n=checkpoint(a); rewind_to(a,m); rewind_to(a,n); return 0; }"
        "" "after the checkpoint")
    ("live_owner" "int bad(Expr *e,Space *s){ Program *p=compile(e,s); change(e); finish(p); return 0; }"
        "" "overlapping loan")
    ("no_keep" "int bad(Expr *e,Space *s){ Program *p=compile(e,s); return run(p); }"
        "" "owned allocation leaves scope")
    ("private_fields" "int bad(const Program *p){ return p->literal->value; }"
        "" "opaque capability representation is private")
    ("false_checkpoint" "const Mark *bad(Arena *a){return checkpoint(a);}"
        "(function bad (returns-mark 0))" "requires one foreign contract")
    ("owner_and_mutation"
        "extern void consume(Program *,Expr *); int bad(Expr *e,Space *s){ Program *p=compile(e,s); consume(p,e); return 0; }"
        "(foreign consume (owns 0 programs) (obligation \"Consumes a program and writes the expression.\"))" "overlapping loan")))
(= (retained:suite)
   (let* (($quick (ct:member --quick (record:options (--quick))))
          ($compilers (if $quick ("gcc") (ow:compilers)))
          ($_header (ct:write (ct:file "cesta.h") (ct:read (ct:source "src/cesta.h"))))
          ($_interface (retained:install (retained:interface)))
          ($source (retained:read "lexer.c")) ($scanner (retained:read "lexer.contracts"))
          ($program (retained:read "program.c")) ($api (retained:read "program.contracts"))
          ($rules (str:concat $api (retained:read "program-unit.contracts")))
          ($passed (foldl-atom $compilers 0 $n $cc
                    (+ $n (+ (retained:positive $cc "lexer" $source $scanner)
                             (retained:positive $cc "program" $program $rules)))))
          ($lexer-errors (retained:lexer-errors)) ($program-errors (retained:program-errors))
          ($a (retained:mutations $source $scanner (if $quick (list:take 3 $lexer-errors) $lexer-errors)))
          ($b (retained:mutations $program $rules (if $quick (list:take 8 $program-errors) $program-errors)))
          ($c (foldl-atom (retained:other-errors) 0 $n ($name $body $contract $why)
                (+ $n (retained:reject $name (str:concat "#include \"program.h\"\n" $body)
                     (str:concat $api $contract) $why))))
          ($counts ($passed $a $b $c))
          ($_all (ct:require (== $counts (if $quick (2 3 8 9) (4 27 27 9))) (RetainedCoverage $counts))))
     (Passed (format-args "Retained owners passed {} sanitized clients, {} ownership refusals and {} cross-unit signature checks."
                        ($passed (+ $a (+ $b $c)) (* 7 (size-atom $compilers)))))))
!(ct:check (collapse (retained:suite)))
