; Hold the wrapper fixed while changing its transitive ABI, ownership
; contract or receipt. Each edit must fail for the corresponding reason.
!(import! &self "cesta_test.metta")
!(import! &self "project_test.metta")

(= (lock:run $dir $args $status)
   (ct:run-options (cons-atom (ct:cesta) $args) ((cwd $dir)) $status))

(= (lock:verify $dir $cc)
   (lock:run $dir ("lock" "--check" "--cc" $cc) 0))

(= (lock:drift $dir $args $kind $name)
   (let* (($doc (project:result $dir (append $args ("--cc" "gcc" "--json")) false))
          ($matches (filter-atom (project:array $doc "diagnostics") $d
             (and (== (diag:field $d "kind") $kind)
                  (if (== $name ()) true (== (json:get $d "symbol") $name))))))
     (ct:require (> (size-atom $matches) 0) (ExpectedDrift $kind $name $doc))))

(= (lock:fixture $upstream)
   (let* (($inc (fixture:dir "upstream"))
          ($_h (fixture:save $inc "ext_types.h" $upstream))
          ($dir (fixture:dir "project"))
          ($_dirs (map-atom ("src" "packages" "packages/ext" "packages/ext/include") $name
                      (ct:mkdir (fixture:path $dir $name))))
          ($_wrap (fixture:save $dir "packages/ext/include/ext_wrap.h" "#include \"ext_types.h\"\n"))
          ($_decl (fixture:save $dir "packages/ext/include/ext_wrap.h.ownership"
                   "(cesta ownership-interface/1\n  (foreign ext_read (obligation \"Reads ExtPacket fields; retains no pointer.\")))\n"))
          ($_receipt (fixture:save $dir "packages/ext/proof.receipt.json" "{\"gate\":\"demo\",\"status\":\"proved\"}\n"))
          ($_impl (fixture:save $dir "src/ext_impl.c"
                   "#include \"ext_wrap.h\"\nuint64_t ext_read(const ExtPacket *p) { return (uint64_t)p->tag + p->payload; }\n"))
          ($_client (fixture:save $dir "src/app.c" (str:join "\n"
                   ("#include \"ext_wrap.h\"" "uint64_t run_app(const ExtPacket *p) { return ext_read(p); }"
                    "int main(void) { ExtPacket pkt = {2, 40, EXT_OK}; return run_app(&pkt) != 42; }" ""))))
          ($_check (fixture:save $dir "src/app.c.ownership" "(cesta ownership-unit/1 (check-all))\n"))
          ($_project (fixture:save $dir "cesta.project" (str:join "\n"
                   ("(cesta project/1 (out \"out\")" "(profile hosted (flags \"-std=c11\" \"-O2\" \"-Wall\" \"-Werror\"))"
                    (format-args "(package ext (include \"packages/ext/include\" {})" ((json:stringify $inc)))
                    "(headers \"packages/ext/include/ext_wrap.h\") (receipt \"packages/ext/proof.receipt.json\"))"
                    "(target app (profile hosted) (use ext) (sources \"src/app.c\" \"src/ext_impl.c\")))" "")))))
     $dir))

(= (lock:publish $dir)
   (let* (($_no-lock (lock:run $dir ("lock" "--check" "--cc" "gcc") nonzero))
          ($_no-check (lock:run $dir ("check" "--cc" "gcc") nonzero))
          ($doc (project:result $dir ("lock" "--cc" "gcc" "--json") true))
          ($_format (diag:fields $doc (("format" "cesta.lock.v1"))))
          (($pkg) (project:array $doc "packages"))
          ($_name (diag:fields $pkg (("name" "ext"))))
          ($_digests (map-atom ("source_sha256" "interface_sha256" "abi_sha256" "receipt_sha256") $key
                      (ct:require (== (str:byte-length (diag:field $pkg $key)) 64) (MissingDigest $key))))
          ($text (ct:read (fixture:path $dir "cesta.lock")))
          ($_header (ct:require (and (ct:contains $text "(cesta lock/1") (ct:contains $text "(package ext")) BadLock))
          ($_verify (lock:verify $dir "gcc"))
          ($_check (project:result $dir ("check" "--cc" "gcc" "--json") true))
          ($_build (lock:run $dir ("build" "--cc" "gcc") 0))
          ($_execute (ct:run ((fixture:path $dir "out/app/app")) 0))
          ($audit (project:result $dir ("audit" "--cc" "gcc" "--json") true))
          (($package) (project:array $audit "packages")))
     (diag:fields $package (("name" "ext") ("receipt_sha256" (diag:field $pkg "receipt_sha256"))))))

(= (lock:edit $dir $file $from $to $reason)
   (let* (($old (ct:read $file))
          ($_edit (ct:write $file (ct:replace-once $old $from $to)))
          ($_reason (lock:drift $dir ("lock" "--check") $reason ()))
          ($_restore (ct:write $file $old)))
     (lock:verify $dir "gcc")))

(= (lock:package)
   (let* (($header (str:join "\n" ("#ifndef EXT_TYPES_H" "#define EXT_TYPES_H" "#include <stdint.h>"
                  "typedef enum { EXT_OK = 0, EXT_BUSY = 1, EXT_FAIL = 2 } ExtCode;"
                  "typedef struct ExtPacket { uint32_t tag; uint64_t payload; ExtCode code; } ExtPacket;"
                  "uint64_t ext_read(const ExtPacket *p);" "#endif" "")))
          ($dir (lock:fixture $header))
          ($_base (lock:publish $dir))
          ($api (ct:file "upstream/ext_types.h"))
          ($_pad (ct:write $api (ct:replace-once $header "uint32_t tag;" "uint32_t tag; uint32_t pad;")))
          ($_abi (lock:drift $dir ("lock" "--check") "lock-abi-drift" "ext"))
          ($_check (lock:drift $dir ("check") "lock-abi-drift" ()))
          ($_build (lock:run $dir ("build" "--cc" "gcc") nonzero))
          ($_restore (ct:write $api $header))
          ($_verify (lock:verify $dir "gcc"))
          ($_interface (lock:edit $dir (fixture:path $dir "packages/ext/include/ext_wrap.h.ownership")
                           "ext_read" "ext_read (nullable 0)" "lock-interface-drift"))
          ($_receipt (lock:edit $dir (fixture:path $dir "packages/ext/proof.receipt.json")
                         "proved" "tampered" "lock-receipt-drift"))
          ($_enum (ct:write $api (ct:replace-once $header "EXT_BUSY = 1, EXT_FAIL = 2"
                                            "EXT_EXTRA = 1, EXT_BUSY = 2, EXT_FAIL = 3")))
          ($_changed (lock:drift $dir ("lock" "--check") "lock-abi-drift" "ext"))
          ($_original (ct:write $api $header)))
     (lock:verify $dir "gcc")))

(= (lock:both $dir)
   (map-atom ("gcc" "clang") $cc (lock:verify $dir $cc)))

(= (lock:pragma $dir $header $pragma)
   (let $_ (fixture:save $dir "api.h" (str:join "\n" ($pragma $header "#pragma pack(pop)" "")))
     (map-atom ("gcc" "clang") $cc
       (fixture:refuse $dir ((ct:cesta) "lock" "--check" "--cc" $cc)
                       "ABI lock does not model #pragma pack"))))

(= (lock:flag $dir $manifest $flag)
   (let $_ (fixture:save $dir "cesta.project" (ct:replace-once $manifest "(pin abi)"
              (format-args "(flags {}) (pin abi)" ((json:stringify $flag)))))
     (fixture:refuse $dir ((ct:cesta) "lock" "--check" "--cc" "gcc")
                     (str:concat "ABI lock does not model " $flag))))

(= (lock:abi)
   (let* (($dir (fixture:dir "abi-only"))
          ($api (fixture:path $dir "api.h"))
          ($project (fixture:path $dir "cesta.project"))
          ($original (str:join "\n" ("#ifndef API_H" "#define API_H" "#include <stdint.h>"
                         "typedef enum { OP_A, OP_B } Op;" "typedef struct { Op op; uint64_t arg; } Msg;"
                         "int dispatch(const Msg *m);" "#endif" "")))
          ($_a (ct:write $api $original))
          ($_b (ct:write $project "(cesta project/1 (out \"out\") (package guest (include \".\") (headers \"api.h\") (pin abi)))\n"))
          ($_pin (lock:run $dir ("lock" "--cc" "gcc") 0))
          ($_comment (ct:write $api (str:concat "/* Documentation only */\n" $original)))
          ($_unchanged (lock:both $dir))
          ($_swap (ct:write $api (ct:replace-once $original "OP_A, OP_B" "OP_B, OP_A")))
          ($_enum (lock:drift $dir ("lock" "--check") "lock-abi-drift" "guest"))
          ($header "#define GUEST_VERSION 1u\nenum { OP_A, OP_B };\nextern int guest_limit;\n")
          ($manifest "(cesta project/1 (out \"out\")\n  (package guest (headers \"api.h\") (abi-constants \"GUEST_VERSION\") (pin abi)))\n")
          ($_guest (ct:write $api $header))
          ($_manifest (ct:write $project $manifest))
          ($_version (lock:run $dir ("lock" "--cc" "gcc") 0))
          ($_same (ct:write $api (ct:replace-once $header "1u" "(4u - 3u)")))
          ($_expression (lock:both $dir))
          ($_restore (ct:write $api $header))
          ($_bump (lock:edit $dir $api "1u" "2u" "lock-abi-drift"))
          ($_extern (lock:edit $dir $api "extern int" "extern long" "lock-abi-drift"))
          ($_remove (ct:write $api (ct:replace-once $header "#define GUEST_VERSION 1u\n" "")))
          ($_required (lock:run $dir ("lock" "--check" "--cc" "gcc") nonzero))
          ($_inactive (ct:write $api (str:concat "#if 0\n#pragma pack(push, 1)\n#endif\n" $header)))
          ($_ignore (lock:verify $dir "gcc"))
          ($_packed (map-atom ("#pragma pack(push, 1)" "_Pragma(\"pack(push, 1)\")") $pragma
                         (lock:pragma $dir $header $pragma)))
          ($_reset (ct:write $api $header))
          ($_flags (map-atom ("-fshort-enums" "-fpack-struct=1") $flag (lock:flag $dir $manifest $flag)))
          ($_source (ct:write $project (ct:replace-once $manifest "(pin abi)" "(pin source)"))))
     (lock:run $dir ("lock" "--cc" "gcc") nonzero)))

(= (lock:main)
   (let* (($_work (ct:begin "lock"))
          ($_package (lock:package))
          ($_abi (lock:abi)))
     (Passed "Package locks detect contract, receipt, transitive layout, enum and constant changes.")))
!(ct:check (collapse (lock:main)))
