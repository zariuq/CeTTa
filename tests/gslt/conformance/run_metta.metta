; MeTTa runner for the host-neutral GSLT core conformance cases (cases_v1.sexp).
!(import! &self langdef)
!(import! &self fs)
!(bind! &cases (new-space))
!(bind! &stats (new-space))

(= (conf:load-list ()) True)
(= (conf:load-list $xs)
   (let ($h $t) (decons-atom $xs)
     (let $_ (add-atom &cases $h)
       (conf:load-list $t))))

(= (conf:load-suite $path)
   (let $text (fs:read-text $path)
     (let (gslt-conformance-suite-v1 $fixtures-block $cases-block) (parse $text)
       (let (fixtures $fixtures-tail) (decons-atom $fixtures-block)
         (let (cases $cases-tail) (decons-atom $cases-block)
           (let $_ (conf:load-list $fixtures-tail)
             (conf:load-list $cases-tail)))))))

!(conf:load-suite "tests/gslt/conformance/cases_v1.sexp")

(= (conf:load-fixture $name)
   (once (match &cases (gslt-language-fixture $name $wire)
           (langdef:load-language-value $wire))))

(= (conf:drain-cursor $cursor $acc)
   (case (gslt:cursor-next $cursor)
     (((Gslt:Item $item) (conf:drain-cursor $cursor (cons-atom $item $acc)))
      ((Gslt:Done) (conf:reverse $acc ()))
      ($other $other))))

(= (conf:reverse () $acc) $acc)
(= (conf:reverse $xs $acc)
   (let ($h $t) (decons-atom $xs)
     (conf:reverse $t (cons-atom $h $acc))))

(= (conf:run-op parse ($lang-path $profile-path $input))
   (let $parser (langdef:load-authored-parser $lang-path $profile-path)
     (let $res (gslt:parse $parser $input)
       (let $_ (langdef:close-authored-parser $parser)
         $res))))

(= (conf:run-op parse-raw ($handle $input))
   (gslt:parse $handle $input))

(= (conf:run-op admit-pattern ($fixture $cat $pat))
   (let $lang (conf:load-fixture $fixture)
     (let $res (gslt:admit-pattern $lang $cat $pat)
       (let $_ (langdef:close-language $lang)
         $res))))

(= (conf:run-op admit-term ($fixture $cat $term))
   (let $lang (conf:load-fixture $fixture)
     (let $res (gslt:admit-term $lang $cat $term)
       (let $_ (langdef:close-language $lang)
         $res))))

(= (conf:run-op admit-term-raw ($handle $cat $term))
   (gslt:admit-term $handle $cat $term))

(= (conf:run-op alpha-equal ($left $right))
   (gslt:alpha-equal $left $right))

(= (conf:run-op free-names ($pat))
   (gslt:free-names $pat))

(= (conf:run-op compose ($presentations))
   (gslt:compose $presentations))

(= (conf:run-op rewrite-steps ($fixture $fuel $work $rels $src))
   (let $lang (conf:load-fixture $fixture)
     (let $opened (gslt:rewrite-steps $lang $fuel $work $rels $src)
       (let $_ (langdef:close-language $lang)
         (case $opened
           (((Gslt:Ok $cursor)
             (let $items (conf:drain-cursor $cursor ())
               (let (Gslt:Ok $exhausted) (gslt:cursor-fuel-exhausted $cursor)
                 (let $_ (gslt:cursor-close $cursor)
                   (Gslt:CursorResult $items $exhausted)))))
            ($refused $refused)))))))

(= (conf:run-op gslt-tcalc ($presentations $modes))
   (gslt:render-tcalc $presentations $modes))

(= (conf:norm-bool $b) (if $b true false))
(= (conf:bool-eq $want $got) (== (conf:norm-bool $want) (conf:norm-bool $got)))

(= (conf:check (expect-ok $want) $got)
   (== $got (Gslt:Ok $want)))

(= (conf:check (expect-bool $want) $got)
   (case $got
     (((Gslt:Ok $b) (conf:bool-eq $want $b))
      ($_ False))))

(= (conf:check (expect-ok-rejected) $got)
   (case $got
     (((Gslt:Ok (Gslt:Rejected $_status $_detail)) True)
      ($_ False))))

(= (conf:check (expect-refused $want-code) $got)
   (case $got
     (((Gslt:Refused $code $_msg) (== $code $want-code))
      ($_ False))))

(= (conf:check (expect-parse-accepted $want-name) $got)
   (case $got
     (((Gslt:Ok (LangDef:AuthoredParseAccepted $name $_binding $_src $_trees))
       (== $name $want-name))
      ($_ False))))

(= (conf:check (expect-parse-rejected $want-name) $got)
   (case $got
     (((Gslt:Ok (LangDef:AuthoredParseRejected $name $_h1 $_h2 $_pos $_exp))
       (== $name $want-name))
      ($_ False))))

(= (conf:check (expect-composition $np $no $ne $nr) $got)
   (case $got
     (((Gslt:Ok (Gslt:Composition $digest $p $o $e $r))
       (and (== $p $np)
            (and (== $o $no)
                 (and (== $e $ne) (== $r $nr)))))
      ($_ False))))

(= (conf:check (expect-cursor $want-items $want-exhausted) $got)
   (case $got
     (((Gslt:CursorResult $items $exhausted)
       (and (== $items $want-items)
            (conf:bool-eq $want-exhausted $exhausted)))
      ($_ False))))

(= (conf:check (expect-tcalc-ok) $got)
   (case $got
     (((Gslt:Ok (Gslt:TcalcProgram $digest $rules $text))
       (> $rules 0))
      ($_ False))))

(= (conf:eval-case $name $op $inputs $expect)
   (let $got (conf:run-op $op $inputs)
     (if (conf:check $expect $got)
         (let $_ (add-atom &stats (Passed $name))
           (PASS $name))
         (let $_ (add-atom &stats (Failed $name $expect $got))
           (FAIL $name $expect $got)))))

!(collapse
   (match &cases (gslt-case $name $op $inputs $expect)
     (conf:eval-case $name $op $inputs $expect)))

!(let $passed (size-atom (collapse (match &stats (Passed $n) $n)))
   (let $failed (size-atom (collapse (match &stats (Failed $n $e $g) $n)))
     (GsltConformanceSummary $passed $failed)))
