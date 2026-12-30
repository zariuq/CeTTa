; A failed write can change the revision. The publisher must acquire a
; new observation even after an unsuccessful mutation.
!(import! &self "protocol_test.metta")
!(ct:begin "certificates")

(= (current:host)
   (str:join "\n"
     (""
      "#include <stdbool.h>"
      "#include <stdint.h>"
      "#include <stdlib.h>"
      "typedef struct {"
      "    unsigned revision, observed, old_snapshot, value, published, calls, failures;"
      "    unsigned bits;"
      "} CurrentContext;"
      "static bool current_is_current(CurrentContext *c) {"
      "    return c->revision == c->observed;"
      "}"
      "static bool current_mutate(CurrentContext *c) {"
      "    ++c->revision;"
      "    c->value += 7;"
      "    ++c->calls;"
      "    return (c->bits & 1u) != 0;"
      "}"
      "static bool current_refresh(CurrentContext *c) {"
      "    ++c->calls;"
      "    if (!(c->bits & 2u)) return false;"
      "    c->observed = c->revision;"
      "    return true;"
      "}"
      "static bool current_publish(CurrentContext *c) {"
      "    if (!current_is_current(c)) abort();"
      "    ++c->calls;"
      "    c->published = c->value;"
      "    return (c->bits & 4u) != 0;"
      "}"
      "#define current_run_CHECKED CHECKED"
      "#include \"current.h\""
      "int main(void) {"
      "    for (unsigned bits = 0; bits < 8; ++bits) {"
      "        CurrentContext c = { .revision=3, .observed=3,"
      "            .value=11, .old_snapshot=11, .bits=bits };"
      "        current_run_outcome outcome = current_run(&c);"
      "        if (c.old_snapshot != 11 || c.value != 18 || c.revision != 4) return 1;"
      "        unsigned calls = !(bits & 1u) ? 1u : !(bits & 2u) ? 2u : 3u;"
      "        if (c.calls != calls || c.published != (calls == 3 ? 18u : 0u)) return 2;"
      "        current_run_outcome expected = !(bits & 1u) ? current_run_raised :"
      "            !(bits & 2u) ? current_run_engine_failure :"
      "            !(bits & 4u) ? current_run_raised : current_run_done;"
      "        if (outcome != expected) return 3;"
      "    }"
      "    return 0;"
      "}"
      "")))

(= (current:run ($compiler $checked) $san)
   (let* (($exe (ct:file "current"))
          ($_cc (pt:build $compiler $checked $san (ct:file "runtime.c") $exe))
          ($_observed (ct:run-options ($exe) ((cwd (ct:work))) 0)))
     8))

(= (current:refusals $name $data)
   (let* (($premature (Call publish (Return done) (Return raised)))
          ($controls (("stale-true" (pt:set $data (6 1 2) $premature))
                      ("stale-false" (pt:set $data (6 1 3) $premature))
                      ("duplicate-invalidation" (pt:add $data (3 1 7) current))
                      ("unknown-clause" (pt:set $data (3 1 7 0) InvalidatesTypo)))))
     (foldl-atom $controls 0 $n $entry
       (let* ((($label $bad) $entry)
              ($input (pt:write $label $name $bad))
              (($_out $err) (ct:run ((ct:cesta) "protocol" "export" $input "Protocols") nonzero))
              ($_diagnostic (ct:require (or (ct:contains $err "unestablished fact")
                                            (or (ct:contains $err "duplicate")
                                                (ct:contains $err "Invalidates"))) ($label $err))))
          (+ $n 1)))))

; Forgetting a fact gives no evidence that the fact has become false.
(= (current:forget $name $data $header)
   (let* (($hooks (Hooks (Hook forget current_refresh guard (Requires) (Uses) (Proves) (Invalidates current))))
          ($new (pt:set (pt:set $data (3) $hooks) (6 1) (Call forget (Return done) (Return done))))
          ($input (pt:write "forget" $name $new))
          ($_export (pt:export $input $header)))
     (ct:require (not (ct:contains (ct:read $header) "\"fact\", \"current\", false")) InvalidationIsNotNegation)))

(= (current:test)
   (let* ((($name $data) (pt:declaration "Current"))
          ($header (ct:file "current.h"))
          ($_export (pt:export (pt:source "Current") $header))
          ($_write (ct:write (ct:file "runtime.c") (current:host)))
          ($runs (foldl-atom (pt:modes) 0 $n $pair
                   (+ $n (+ (current:run $pair false) (current:run $pair true)))))
          ($refused (current:refusals $name $data))
          ($_forget (current:forget $name $data $header))
          ($_count (ct:require (== ($runs $refused) (64 4)) CurrentCoverage))
          ($_summary (ct:summary "protocol-certificates-summary.json"
            (JsonObject ((JsonPair "compiler_sha256" (ct:sha256 (ct:cesta)))
                         (JsonPair "runtime_controls" $runs) (JsonPair "refusals" $refused))))))
     (Passed "Currentness certificates checked 64 changing states and four refusals.")))
!(ct:check (collapse (current:test)))
