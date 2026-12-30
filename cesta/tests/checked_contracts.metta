; Derive interface obligations independently from the permission plan.
; Compare them with the JSON contract, including mode-dependent separation.
!(import! &self "cesta_test.metta")
!(import! &self "diagnostic_test.metta")
!(import! &self "checked_test.metta")
!(import! &self "span_test.metta")

(= (contract:read $source)
   (let ($text $_err) (ct:run ((ct:cesta) "checked" "contract" $source) 0)
     (diag:object $text)))

(= (contract:width $kind $word)
   (case $kind
     ((bool 1) (u8 1) (u16 2) (u32 4) (u64 8) (usize (/ $word 8))
      ($_ (ct:fail (UnknownElement $kind))))))

(= (contract:span $kind $mode $word)
   (let* (($_mode (ct:require (ct:member $mode (read write own array)) (UnknownMode $mode)))
          ($n (contract:width $kind $word))
          ($name (repr $kind))
          ($permission (repr $mode)))
     (JsonObject ((JsonPair "element" $name) (JsonPair "mode" $permission)
                  (JsonPair "element_bytes" $n) (JsonPair "alignment" "c-alignof")
                  (JsonPair "count_limit" "PTRDIFF_MAX/element_bytes")))))

(= (contract:slot $type $word)
   (case $type
     (((span $e $mode) (contract:span $e $mode $word))
      ($short
       (if (ct:member $short (read write own array))
           (contract:span u8 $short $word)
           (let* (($_ok (ct:require (ct:member $short (unit bool u8 u16 u32 u64 usize)) (InvalidScalar $short)))
                  ($name (repr $short)))
              (JsonObject ((JsonPair "scalar" $name)))))))))

(= (contract:apart $first $second)
   (let* (($a (json:get $first "mode")) ($b (json:get $second "mode")))
     (and (and (not (== $a JsonNull)) (not (== $b JsonNull)))
          (not (and (== $a "read") (== $b "read"))))))

(= (contract:pairs $slots)
   (let $n (size-atom $slots)
     (foldl-atom (list:range $n) () $pairs $i
       (foldl-atom (list:range (+ $i 1) $n) $pairs $current $j
         (if (contract:apart (index-atom $slots $i) (index-atom $slots $j))
             (append $current ((JsonArray ($i $j)))) $current)))))

(= (contract:expected $module $word $decl)
   (let* ((($tag $name (cons params $args) (returns $output $from)
                  (cons effects $_effects) (cons allocator $alloc) (cons checks $_checks)) $decl)
          ($_function (ct:require (== $tag function) (ExpectedFunction $name)))
          ($_origin (ct:require (>= $from -1) (BadBorrowOrigin $name $from)))
          ($_allocator (ct:require (ct:member (size-atom $alloc) (0 2)) (BadAllocator $name $alloc)))
          ($slots (map-atom $args $type (contract:slot $type $word)))
          ($pairs (contract:pairs $slots))
          ($result (contract:slot $output $word))
          ($symbol (str:join "_" ($module (repr $name)))))
     (Expected (repr $name) $symbol $slots $result (JsonArray $pairs) $from)))

(= (contract:equal-type (JsonObject $a) (JsonObject $b))
   (== (sort-atom $a) (sort-atom $b)))

(= (contract:matches (Expected $name $symbol $slots $result $separate $from) $row)
   (let* (((JsonArray $params) (diag:field $row "params"))
          ($args (map-atom $params $p (diag:field $p "type")))
          ($same (if (== (size-atom $args) (size-atom $slots))
                     (foldl-atom (list:range (size-atom $args)) true $ok $i
                       (and $ok (contract:equal-type (index-atom $args $i) (index-atom $slots $i))))
                     false)))
      (and $same
        (and (contract:equal-type $result (diag:field $row "result"))
          (and (== $name (diag:field $row "name"))
            (and (== $symbol (diag:field $row "symbol"))
              (and (== $separate (diag:field $row "separate"))
                   (== $from (diag:field $row "borrowed_from")))))))))

; Mutate only the submitted interface. The expected side stays fixed.
(= (contract:edit (JsonObject $pairs) $key $value)
   (let $next (map-atom $pairs (JsonPair $name $item)
                  (if (== $name $key) (JsonPair $name $value) (JsonPair $name $item)))
     (JsonObject $next)))

(= (contract:deny $goal $old $changed $label)
   (let $_changed (ct:require (not (== $old $changed)) (MutationMissed $label))
       (ct:require (not (contract:matches $goal $changed)) (MutationAccepted $label $goal))))

(= (contract:change-type $goal $row $params $first $key $value)
   (let* (($new (contract:edit (diag:field $first "type") $key $value))
          ($next (map-atom $params $param
                    (if (== $param $first) (contract:edit $param "type" $new) $param)))
          ($changed (contract:edit $row "params" (JsonArray $next))))
     (contract:deny $goal $row $changed $key)))

(= (contract:mutations $goal $row)
   (let* (((JsonArray $pairs) (diag:field $row "separate"))
          ($invalid (JsonArray (append $pairs ((JsonArray (0 0))))))
          ($_separate (contract:deny $goal $row (contract:edit $row "separate" $invalid) separation))
          ($shift (if (== (diag:field $row "borrowed_from") 0) -1 0))
          ($_borrow (contract:deny $goal $row (contract:edit $row "borrowed_from" $shift) lifetime))
          ((JsonArray $params) (diag:field $row "params"))
          ($typed (filter-atom $params $p
                    (not (== (json:get (diag:field $p "type") "element") JsonNull)))))
     (if (== $typed ()) 2
         (let* (($first (car-atom $typed)) ($type (diag:field $first "type"))
                ($width (+ 1 (diag:number $type "element_bytes")))
                ($mode (if (== (diag:field $type "mode") "read") "write" "read"))
                ($_width (contract:change-type $goal $row $params $first "element_bytes" $width))
                ($_mode (contract:change-type $goal $row $params $first "mode" $mode)))
           4))))

(= (contract:page $file $index)
   (let* (($doc (contract:read $file))
          (($wire $_err) (ct:run ((ct:cesta) "checked" "plan" $file) 0))
          ($plan (parse $wire))
          ($_tag (ct:require (== (car-atom $plan) CheckedPermissions) (NotPermissions $file)))
          ($_version (ct:require (ct:member (index-atom $plan 1) ("cesta-permissions/1" "cesta-permissions/2"))
                                 (UnknownPlan $file)))
          ((module $id) (index-atom $plan 2))
          ((word-bits $word) (index-atom $plan 3))
          ($_word (ct:require (ct:member $word (32 64)) (UnknownWord $word)))
          ($name (repr $id))
          ($_identity (diag:fields $doc (("format" "cesta-span-contract/1") ("module" $name) ("word_bits" $word))))
          ($declarations (filter-atom (list:drop 4 $plan) $d (== (car-atom $d) function)))
          ((JsonArray $rows) (diag:field $doc "functions"))
          ($n (size-atom $rows))
          ($_all (ct:require (== $n (size-atom $declarations)) (MissingFunctions $file)))
          ($bad (foldl-atom (list:range $n) 0 $total $i
                  (let* (($row (index-atom $rows $i))
                         ($goal (contract:expected $name $word (index-atom $declarations $i)))
                         ($_equal (ct:require (contract:matches $goal $row) (IncorrectInterface $goal $row))))
                     (+ $total (contract:mutations $goal $row)))))
          ($moved (ck:save (format-args "relocated-{}.cesta" ($index)) (ct:read $file)))
          ($_stable (ct:require (== (contract:read $moved) $doc) (ChangedByRelocation $file))))
     ($n $bad)))

(= (contract:pairs-page)
   (let* (($body (str:join "" (
             "(fn pairs (params (a (span u32 read)) (b (span u32 read)) (c usize)"
             " (d (span u32 write)) (e (span u32 own))) (returns unit) (effects heap)"
             " (body (require (le (len a) (len d))) (var local usize c)"
             " (require (le local (len d))) (return)))")))
          ($file (ck:save "pairs.cesta" (span:document $body)))
          ((JsonArray ($only)) (diag:field (contract:read $file) "functions"))
          ($expected (JsonArray ((JsonArray ("le" (JsonArray ("len" "a")) (JsonArray ("len" "d")))))))
          ($_initial (ct:require (== (diag:field $only "entry_requires") $expected) (ChangedRequirements $only))))
     $file))

(= (contract:foreign-page)
   (let* (($obligation "Reads a and writes b within their extents; mémoire λ; retains no pointer.")
          ($body (str:join "" (
             "(foreign external_call external_copy"
             " (params (a (span u32 read) data) (b (span u32 write) data_len))"
             " (returns unit) (effects) (obligation " (json:stringify $obligation) "))"
             " (fn relay (params (a (span u32 read)) (b (span u32 write))) (returns unit) (effects)"
             " (body (call external_call a b) (return)))")))
          ($file (ck:save "projected.cesta" (span:document $body)))
          ((JsonArray ($foreign)) (diag:field (contract:read $file) "foreign"))
          ; Each JSON scalar preserves one original byte.
          ($actual (str:from-bytes (str:codepoint-values (diag:field $foreign "obligation"))))
          ($_exact (ct:require (== $actual $obligation) (ChangedObligation $actual))))
     $file))

(= (contract:word)
   (let* (($body (span:document "(fn f (params (a (span usize read))) (returns unit) (effects) (body (return)))"))
          ($file (ck:save "word32.cesta" (ct:replace-once $body "(word-bits 64)" "(word-bits 32)")))
          ((JsonArray ($fn)) (diag:field (contract:read $file) "functions"))
          ((JsonArray ($arg)) (diag:field $fn "params")))
     (diag:fields (diag:field $arg "type") (("element_bytes" 4)))))

(= (contract:import)
   (let* (($_copy (ck:save "copy_library.cesta" (ct:read (ck:example "CopySpan"))))
          ($fn (str:join "" (
               "(fn relay (params (a (span u32 read)) (b (span u32 write))) (returns unit) (effects)"
               " (body (call Copy_copy_u32 a b) (return)))")))
          ($page (span:module "spans" "(import \"copy_library.cesta\" as Copy)" $fn))
          ($file (ck:save "importer.cesta" $page))
          ((JsonArray ($row)) (diag:field (contract:read $file) "functions")))
     (diag:fields $row (("name" "relay") ("separate" (JsonArray ((JsonArray (0 1)))))
                        ("entry_requires" (JsonArray ()))))))

(= (contract:dangling)
   (let* (($fn "(fn escape (params (a read)) (returns read from a) (effects) (body (array local 4) (borrow b read local) (return b)))")
          ($file (ck:save "dangling.cesta" (span:document $fn)))
          ($output (ct:file "refused.json"))
          ($_error (ct:run ((ct:cesta) "checked" "contract" $file "-o" $output) nonzero)))
     (ct:require (not (fs:exists $output)) "dangling borrow yielded a contract")))

(= (contract:main)
   (let* (($files ((span:source) (ck:example "CopySpan") (ck:example "ByteViews") (ck:example "Owners")
                   (contract:pairs-page) (contract:foreign-page)))
          (($n $refused) (foldl-atom (list:range (size-atom $files)) (0 0) ($count $bad) $i
                           (let ($seen $mutants) (contract:page (index-atom $files $i) $i)
                             ((+ $count $seen) (+ $bad $mutants)))))
          ($_width (contract:word))
          ($_library (contract:import))
          ($_invalid (contract:dangling)))
     (Passed (format-args "{} emitted span interfaces matched their plans. MeTTa rejected {} contract mutations." ($n $refused)))))

!(ct:begin "checked-contracts")
!(ct:check (collapse (contract:main)))
