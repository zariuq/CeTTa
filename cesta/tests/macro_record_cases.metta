; Shared checks for declaration families. C11 machine code is compared
; by instruction sections, which exclude source file metadata. GCC can
; put all of an optimized main in .text.startup and leave .text empty.
(= (record:owner) "record member receiver has its declared owner")
(= (record:flags) ("-std=c11" "-pedantic-errors" "-Wall" "-Wextra" "-Werror" "-g0"))

(= (record:host $text)
   (if (== $text "") "" (format-args "(native {})" ((json:stringify $text)))))

(= (record:source $name $module $family $forms $before $after $contracts)
   (let* (($ownership (if (== $contracts none) ""
                        (format-args "(ownership (check-all) {})" ($contracts))))
          ($all (str:join " " ($ownership (fixture:use $module $family)
                                (record:host $before) $forms (record:host $after)))))
     (fixture:save (ct:work) (str:concat $name ".cesta") (fixture:document $all))))

(= (record:export $name $source)
   (let* (($tool (ct:cesta))
          ($out (ct:file (str:concat $name ".c")))
          ($plan (ct:file (str:concat $name ".plan")))
          ($_exported (ct:run ($tool "export-c" $source "-o" $out "--plan" $plan) 0)))
     $out))

(= (record:guard $export $expected)
   (let* (($text (ct:read $export))
          ($count (- (size-atom (str:split (record:owner) $text)) 1)))
     (ct:require (== $count $expected) (ReceiverGuards $export $count $expected))))

(= (record:text $cc $stem $opt $source $route)
   (let* (($name (format-args "{}-{}{}-{}" ($stem $cc $opt $route)))
          ($obj (ct:file (str:concat $name ".o")))
          ($code (ct:file (str:concat $name ".text")))
          ($startup (ct:file (str:concat $name ".startup")))
          ($flags (append (record:flags) ($opt "-c" $source "-o" $obj)))
          ($cmd (if (== $route direct) (fixture:cc $cc () $flags) (cons-atom $cc $flags)))
          ($_compiled (ct:run $cmd 0))
          ($_text (ct:run ("objcopy" "-O" "binary" "--only-section=.text" $obj $code) 0))
          ($_startup (ct:run ("objcopy" "-O" "binary" "--only-section=.text.startup" $obj $startup) 0))
          ($size (+ (str:byte-length (ct:read $code)) (str:byte-length (ct:read $startup))))
          ($_nonempty (ct:require (> $size 0) (MissingCode $obj))))
     ($code $startup)))

(= (record:same-text ($body $startup) ($ref $ref-startup))
   (let $_text (ct:same-bytes $body $ref)
     (ct:same-bytes $startup $ref-startup)))

(= (record:run $cc $name $source $opt)
   (let* (($args (if (== $opt sanitizer)
                   ("-O1" "-fsanitize=address,undefined" "-fno-pie" "-no-pie") ($opt)))
          ($exe (ct:file (format-args "{}-{}-{}" ($name $cc $opt))))
          ($flags (append (record:flags) $args))
          ($_built (ct:run (append (cons-atom $cc $flags) ($source "-o" $exe)) 0)))
     (ct:run ($exe) 0)))

(= (record:invalid $argv)
   (let ($_out $err) (ct:run $argv nonzero)
     (ct:require (not (== $err "")) (MissingRefusalDiagnostic $argv))))

(= (record:mutate $family $source ($name $old $new $mode))
   (let* (($tool (ct:cesta))
          ($path (ct:file (str:concat $name ".module")))
          ($text (if (== $mode once) (ct:replace-once $source $old $new) (ct:replace $source $old $new)))
          ($_edit (ct:require (not (== $text $source)) (MutationMissed $name)))
          ($_write (ct:write $path $text)))
     (record:invalid ($tool "check-macros" $path $family))))

(= (record:bad-export $name $source)
   (let* (($tool (ct:cesta)) ($out (ct:file (str:concat $name ".c"))))
     (record:invalid ($tool "export-c" $source "-o" $out))))

; Verify generated callback code against the direct implementation and
; run the exported program under both optimizers and both sanitizers.
(= (cursor:compiler $cc $name $export $manual)
   (let* (($code (record:text $cc $name "-O2" $export expanded))
          ($ref (record:text $cc $name "-O2" $manual manual))
          ($_same (record:same-text $code $ref)))
     (map-atom ("-O0" "-O2" sanitizer) $opt (record:run $cc $name $export $opt))))

(= (cursor:positive $name $module $forms $types $host $contracts $impl)
   (let* (($source (record:source $name $module "Cursors" $forms $types $host $contracts))
          ($out (record:export $name $source))
          ($_guard (record:guard $out 1))
          ($ref (fixture:save (ct:work) (str:concat $name "-by-hand.c") (str:join "" ($types $impl $host)))))
     (map-atom ("gcc" "clang") $cc (cursor:compiler $cc $name $out $ref))))

(= (cursor:deny $cc $source $diagnostic)
   (let* (($cmd (fixture:cc $cc () ("-std=c11" "-fsyntax-only" $source)))
          ($err (ct:refuse $cmd $diagnostic)))
     (ct:require (ct:contains $err "ownership") (NotAnOwnershipRefusal $cc $source $err))))

(= (cursor:types) "typedef struct { int value; } Context;
typedef const int *(*Read)(const Context *);
static const int *first(const Context *c) { return &c->value; }
static const int *second(const Context *c) { return &c->value; }
")
(= (cursor:host) "int main(void) { Context c={7}; IntCursor cur={&c,first};
  int a=*next_int(&cur); cur.next=second; return a+*next_int(&cur)!=14; }
")
(= (cursor:contracts) "(callback Read (targets first second))
(function first (returns-borrow 0 value))
(function second (returns-borrow 0 value))")
(= (cursor:manual) "typedef struct IntCursor { const Context *ctx; Read next; } IntCursor;
static inline const int *next_int(const IntCursor *self) { return self->next(self->ctx); }
")
(= (cursor:form) "(read-cursor int Context Read IntCursor next_int)")

(= (cursor:refusals)
   (let* (($third "static const int *third(const Context *c) { return &c->value; }\n")
          ($contract (cursor:contracts))
          ($base (cursor:types))
          ($host (cursor:host)))
     (("generated_contract_wrong"
       (str:concat $contract " (function next_int (returns-static))")
       $base $host "duplicate function ownership contract")
      ("generated_contract_missing" $contract $base $host "no declared lifetime origin")
      ("unlisted_target" (str:concat $contract " (function third (returns-borrow 0 value))")
       (str:concat $base $third)
       "int main(void){Context c={0};IntCursor cur={&c,third};return *next_int(&cur);}"
       "admitted implementation")
      ("null_callback" $contract $base
       "int main(void){Context c={0};IntCursor cur={&c,0};return *next_int(&cur);}"
       "non-null field contract")
      ("result_outlives_write" $contract $base
       "int main(void){Context c={0};IntCursor cur={&c,first};const int*p=next_int(&cur);c.value=2;return *p;}"
       "overlapping loan")
      ("dangling_context"
       (str:concat $contract " (function bad (returns-record ((ctx) static) ((next) static)))") $base
       "IntCursor bad(void){Context c={0};IntCursor cur={&c,first};return cur;} int main(void){return 0;}"
       "declared input lifetime"))))

(= (cursor:missing $module)
   (let* (($old "(function (LocalRef \"ordinary\" run) (\"returns-borrow\" 0 (LocalRef \"member\" ctx)))")
          ($text (ct:replace-once (ct:read $module) $old "")))
     (fixture:save (ct:work) "missing-result.module" $text)))

(= (cursor:refuse $module ($name $contracts $before $after $marker))
   (let* (($selected (if (== $name "generated_contract_missing") (cursor:missing $module) $module))
          ($path (record:source (str:concat "cursor-" $name) $selected "Cursors" (cursor:form)
                  $before $after $contracts)))
     (map-atom ("gcc" "clang") $cc (cursor:deny $cc $path $marker))))

(= (cursor:bad-shape $module ($label $forms))
   (let* (($name (str:concat "cursor-" $label))
          ($path (record:source $name $module "Cursors" $forms (cursor:types) "" none)))
     (record:bad-export $name $path)))

(= (cursor:test $module)
   (let* (($_good (cursor:positive "cursor" $module (cursor:form) (cursor:types)
                   (cursor:host) (cursor:contracts) (cursor:manual)))
          ($bad (map-atom (cursor:refusals) $row (cursor:refuse $module $row)))
          ($shapes (("colliding_exports" "(read-cursor int Context Read Same Same)")
                    ("wrong_name" "(read-cursor int Context Read (call foo) next_int)")
                    ("opaque_context" "(read-cursor int (native \"Context\") Read IntCursor next_int)")))
          ($rejected (map-atom $shapes $row (cursor:bad-shape $module $row))))
     (ct:require (and (== (size-atom $bad) 6) (== $rejected (true true true))) (MissedCursors $bad $rejected))))

(= (state-cursor:types) "typedef struct { const int *item; unsigned left; } Context;
typedef const int *(*Step)(Context *);
static const int *first(Context *c) {
  if (!c->left) return 0;
  --c->left;
  return c->item;
}
")
(= (state-cursor:host) "int main(void) {
  int value=7; Context initial={&value,2};
  IntCursor cursor={initial,first};
  const int *a=next_int(&cursor);
  if (!a || *a!=7 || cursor.ctx.left!=1 || initial.left!=2) return 1;
  const int *b=next_int(&cursor);
  if (!b || *b!=7 || cursor.ctx.left!=0 || initial.left!=2) return 2;
  if (next_int(&cursor)) return 3;
  return 0;
}
")
(= (state-cursor:contracts) "(record Context (field item (borrow read nullable)))
(callback Step (targets first))
(function first (returns-borrow 0 item nullable))")
(= (state-cursor:form) "(state-cursor int Context Step item IntCursor next_int)")
(= (state-cursor:manual)
   "typedef struct IntCursor { Context ctx; Step next; } IntCursor;
static inline const int *next_int(IntCursor *self) { return self->next(&self->ctx); }\n")

(= (state-cursor:refusals)
   (("dangling_state"
     "const int *bad(void) { int x=0; Context c={&x,1}; IntCursor cursor={c,first}; return next_int(&cursor); }"
     " (function bad (returns-static nullable))" "static lifetime")
    ("mutated_borrow"
     "int main(void) { int x=0; Context c={&x,1}; IntCursor cursor={c,first};
       const int *p=next_int(&cursor); x=2; return p?*p:0; }"
     "" "overlapping loan")
    ("wrong_callback"
     "static const int *other(Context*c){return c->item;}
      int main(void){int x=0;Context c={&x,1};IntCursor cursor={c,other};return next_int(&cursor)!=0;}"
     " (function other (returns-borrow 0 item nullable))" "admitted implementation")
    ("null_callback"
     "int main(void){int x=0;Context c={&x,1};IntCursor cursor={c,0};return next_int(&cursor)!=0;}"
     "" "non-null field contract")))

(= (state-cursor:reject $module ($name $body $extra $marker))
   (let* (($contracts (str:concat (state-cursor:contracts) $extra))
          ($path (record:source (str:concat "state-" $name) $module "Cursors" (state-cursor:form)
                  (state-cursor:types) $body $contracts)))
     (cursor:deny "gcc" $path $marker)))

(= (state-cursor:edits)
   (("unbound_identity" "(NameArgument origin)" "(NameArgument absent)" all)
    ("unbound_local" "(LocalRef \"member\" ctx) (NameArgument origin)"
                     "(LocalRef \"member\" absent) (NameArgument origin)" all)
    ("authority_injection" "(Contracts\n" "(Contracts\n (unchecked hidden)\n" once)))

; A compound type is valid as ordinary C syntax. The optional contract
; requires a single identifier because it names the callback contract.
(= (state-cursor:compound $module)
   (let* (($tool (ct:cesta))
          ($forms (ct:replace-once (state-cursor:form) "Step item" "(const Step) item"))
          ($types (state-cursor:types))
          ($host (state-cursor:host))
          ($checked (record:source "compound-name" $module "Cursors" $forms $types $host (state-cursor:contracts)))
          ($out (ct:file "compound-name.c"))
          ($_deny (ct:refuse ($tool "export-c" $checked "-o" $out) "requires one C identifier"))
          ($source (record:source "compound-name-plain" $module "Cursors" $forms $types $host none))
          ($plain (record:export "compound-name-plain" $source)))
     (map-atom ("gcc" "clang") $cc (record:run $cc "compound-name-plain" $plain "-O2"))))

(= (state-cursor:test $module)
   (let* (($types (state-cursor:types))
          ($host (state-cursor:host))
          ($contracts (state-cursor:contracts))
          ($forms (state-cursor:form))
          ($_good (cursor:positive "state-cursor" $module $forms $types $host $contracts (state-cursor:manual)))
          ($declared (str:concat $contracts
             "\n(record IntCursor (field next (callback Step)))\n(function next_int (returns-borrow 0 ctx item nullable))"))
          ($explicit (record:source "state-cursor-explicit" $module "Cursors" $forms $types $host $declared))
          ($_same (record:export "state-cursor-explicit" $explicit))
          ($bad (map-atom (state-cursor:refusals) $row (state-cursor:reject $module $row)))
          ($text (ct:read $module))
          ($edits (map-atom (state-cursor:edits) $edit (record:mutate "Cursors" $text $edit)))
          ($_checked (ct:require (and (== $bad (true true true true)) (== $edits (true true true)))
                                (MissingStateCursorRefusals $bad $edits))))
     (state-cursor:compound $module)))
