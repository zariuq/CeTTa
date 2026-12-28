; A conjecture is only certified for its observed prefix. A new
; language Space is used for each generated function. Nothing installs
; a global equation, and a tested extrapolation is not an axiom.
!(import! &self learn)
!(import! &self image)
!(import-as! &self probability dm)

(= (skill:fit $prefix $limit)
   (case (learn:discover $prefix $limit)
     (((Recurrence $init $cs) (Candidate $prefix (Recurrence $init $cs)))
      ($open $open))))
(= (skill:admit $idea)
   (case $idea
     (((Candidate $prefix $rule)
        (case (learn:check $rule $prefix)
          ((Fits
            (let* (($source (learn:generate $rule))
                   ($module (module:install $source)))
              (Hypothesis $prefix $rule $module)))
           ($bad (Refused $bad)))))
      ($other (Refused $other)))))
(= (skill:evidence (Hypothesis $prefix $rule $module)) (Candidate $prefix $rule))
(= (skill:query (Hypothesis $prefix $rule $module) $index)
   (if (learn:order $index)
      (module:query $module (quote (sequence $index)))
      BadIndex))
(= (skill:image (Hypothesis $prefix $rule $module)) (image:pack (module:inspect $module)))

; A new observation can contradict the forecast without falsifying
; the previously observed prefix. The older source remains available.
(= (skill:revise (Hypothesis $prefix $rule $module) $y)
   (if (dm:exact $y)
     (let (Answers ($guess)) (skill:query (Hypothesis $prefix $rule $module) (size-atom $prefix))
       (let $new (learn:snoc $prefix $y)
         (if (== $guess $y)
           (Continues (Hypothesis $new $rule $module))
           (Counterexample (size-atom $prefix) $guess $y (Observations $new)))))
     Malformed))

; Create a working copy from the evidence, not from externally
; supplied executable code. Compiling it keeps the original module
; available for comparison. Check new values before installing.
(= (skill:prepare $hyp)
   (case (skill:evidence $hyp)
     (((Candidate $seq $rule)
        (if (== (learn:check $rule $seq) Fits)
          (new $local
            (let* (($doc (learn:generate $rule))
                   ($_ (foldl-atom (cdr-atom $doc) () $u (Record $r) (add-atom $local $r)))
                   ($code (quote (method:prepare (fn n (sequence n)))))
                   ($f (in $local (run $code))))
              (Procedure $local $f)))
          Rejected))
      ($other Rejected))))
(= (skill:apply (Procedure $local $f) $n)
   (if (learn:order $n) (in $local (App $f $n)) BadIndex))
(= (skill:stats (Procedure $local $f)) (method:stats $f))

; Cross-sequence recurrence templates with provenance, anti-duplicate
; support, dynamic source withdrawal, and conservative specialization.
; A template (Template (w1 ... wk)) abstracts an affine recurrence
; over fresh initial seeds and a fresh per-sequence offset c0.
(= (skill:closed $x)
   (case (scope:generalize $x)
     (((Contextual 0 $term) True)
      ($open False))))

(= (skill:library-empty) (Library () ()))

(= (skill:support? $entry)
   (if (skill:closed $entry)
     (case $entry
       (((Support $id $prefix $rule (Template $weights))
         (if (and (learn:exact $prefix) (and (learn:formed $rule) (learn:exact $weights)))
           (let (Recurrence $init $cs) $rule
             (and (== (cdr-atom $cs) $weights)
                  (== (learn:check $rule $prefix) Fits)))
           False))
        ($other False)))
     False))

(= (skill:support-list? $xs)
   (if (== (get-metatype $xs) Expression)
     (foldl-atom $xs True $ok $entry (and $ok (skill:support? $entry)))
     False))

(= (skill:unique-ids? $entries)
   (let $ids (map-atom $entries $e (case $e (((Support $sid $p $r $t) $sid) ($o Bad))))
     (== (size-atom (unique-atom $ids)) (size-atom $ids))))

(= (skill:unique-prefixes? $entries)
   (let $ps (map-atom $entries $e (case $e (((Support $sid $p $r $t) $p) ($o Bad))))
     (== (size-atom (unique-atom $ps)) (size-atom $ps))))

(= (skill:library? $lib)
   (if (skill:closed $lib)
     (case $lib
       (((Library $live $withdrawn)
         (if (and (skill:support-list? $live) (skill:support-list? $withdrawn))
           (and (skill:unique-ids? (union-atom $live $withdrawn))
                (skill:unique-prefixes? $live))
           False))
        ($other False)))
     False))

(= (skill:has-id $entries $id)
   (foldl-atom $entries False $hit $entry
     (or $hit (case $entry (((Support $sid $p $r $t) (== $sid $id)) ($other False))))))

(= (skill:prefix-owner $entries $prefix)
   (foldl-atom $entries None $hit $entry
     (case $hit
       ((None (case $entry
                (((Support $sid $p $r $t) (if (== $p $prefix) (Some $sid) None))
                 ($other None))))
        ($found $found)))))

; Duplicate source IDs are rejected across both live and withdrawn records.
; Live prefix uniqueness prevents aliased clones from manufacturing support >= 2.
(= (skill:add-checked $lib $id $prefix $rule)
   (let (Library $live $withdrawn) $lib
     (if (or (skill:has-id $live $id) (skill:has-id $withdrawn $id))
       (DuplicateSource $id $lib)
       (case (skill:prefix-owner $live $prefix)
         (((Some $owner) (DuplicatePrefix $id $owner $lib))
          (None
            (if (== (learn:check $rule $prefix) Fits)
              (let* (((Recurrence $init $cs) $rule)
                     ($tmpl (Template (cdr-atom $cs)))
                     ($entry (Support $id $prefix $rule $tmpl))
                     ($next (Library (learn:snoc $live $entry) $withdrawn)))
                (Learned $next $id $tmpl $rule))
              (Unlearned $id InvalidCertificate $lib))))))))

(= (skill:observe-source $lib $id $prefix $limit)
   (if (and (skill:library? $lib)
            (and (skill:closed $id)
                 (and (skill:closed $prefix)
                      (and (learn:exact $prefix)
                           (and (skill:closed $limit) (learn:order $limit))))))
     (let (Library $live $withdrawn) $lib
       (if (or (skill:has-id $live $id) (skill:has-id $withdrawn $id))
         (DuplicateSource $id $lib)
         (case (skill:prefix-owner $live $prefix)
           (((Some $owner) (DuplicatePrefix $id $owner $lib))
            (None
              (case (learn:discover $prefix $limit)
                (((Recurrence $init $cs)
                  (skill:add-checked $lib $id $prefix (Recurrence $init $cs)))
                 ($open (Unlearned $id $open $lib)))))))))
     Malformed))

(= (skill:record-checked $lib $id $prefix $rule)
   (if (and (skill:library? $lib)
            (and (skill:closed $id)
                 (and (skill:closed $prefix)
                      (and (learn:exact $prefix)
                           (if (skill:closed $rule) (learn:formed $rule) False)))))
     (skill:add-checked $lib $id $prefix $rule)
     Malformed))

(= (skill:record-all $lib $items)
   (if (and (skill:library? $lib)
            (and (skill:closed $items) (== (get-metatype $items) Expression)))
     (foldl-atom $items (Batch $lib 0 0 0) $acc $item
       (case $acc
         (((Batch $cur $ok $dup $skip)
           (case $item
             (((Checked $id $prefix $rule)
               (if (and (learn:exact $prefix) (learn:formed $rule))
                 (case (skill:add-checked $cur $id $prefix $rule)
                   (((Learned $next $sid $tmpl $r) (Batch $next (+ $ok 1) $dup $skip))
                    ((DuplicateSource $sid $same) (Batch $same $ok (+ $dup 1) $skip))
                    ((DuplicatePrefix $sid $own $same) (Batch $same $ok (+ $dup 1) $skip))
                    ((Unlearned $sid $why $same) (Batch $same $ok $dup (+ $skip 1)))
                    ($bad Malformed)))
                 Malformed))
              ($bad Malformed))))
          ($err $err))))
     Malformed))

(= (skill:observe-all $lib $items $limit)
   (if (and (skill:library? $lib)
            (and (skill:closed $items)
                 (and (== (get-metatype $items) Expression)
                      (and (skill:closed $limit) (learn:order $limit)))))
     (foldl-atom $items (Batch $lib 0 0 0) $acc $item
       (case $acc
         (((Batch $cur $ok $dup $skip)
           (case $item
             (((Source $id $prefix)
               (if (learn:exact $prefix)
                 (let (Library $live $withdrawn) $cur
                   (if (or (skill:has-id $live $id) (skill:has-id $withdrawn $id))
                     (Batch $cur $ok (+ $dup 1) $skip)
                     (case (skill:prefix-owner $live $prefix)
                       (((Some $owner) (Batch $cur $ok (+ $dup 1) $skip))
                        (None
                          (case (learn:discover $prefix $limit)
                            (((Recurrence $init $cs)
                              (case (skill:add-checked $cur $id $prefix (Recurrence $init $cs))
                                (((Learned $next $sid $tmpl $rule) (Batch $next (+ $ok 1) $dup $skip))
                                 ($bad (Batch $cur $ok $dup (+ $skip 1))))))
                             ($open (Batch $cur $ok $dup (+ $skip 1))))))))))
                 Malformed))
              ($bad Malformed))))
          ($err $err))))
     Malformed))

(= (skill:withdraw-source $lib $id)
   (if (and (skill:library? $lib) (skill:closed $id))
     (let (Library $live $withdrawn) $lib
       (if (not (skill:has-id $live $id))
         (UnknownSource $id $lib)
         (let* (($kept (filter-atom $live $e
                         (case $e (((Support $sid $p $r $t) (not (== $sid $id))) ($o True)))))
                ($dropped (filter-atom $live $e
                            (case $e (((Support $sid $p $r $t) (== $sid $id)) ($o False)))))
                ($next-w (foldl-atom $dropped $withdrawn $acc $e (learn:snoc $acc $e))))
           (Withdrew (Library $kept $next-w) $id))))
     Malformed))

(= (skill:template-ids $entries $tmpl)
   (foldl-atom $entries () $acc $e
     (case $e
       (((Support $sid $p $r $t) (if (== $t $tmpl) (learn:snoc $acc $sid) $acc))
        ($o $acc)))))

(= (skill:distinct-templates $entries)
   (foldl-atom $entries () $acc $e
     (case $e
       (((Support $sid $p $r $t)
         (if (foldl-atom $acc False $has $x (or $has (== $x $t)))
           $acc (learn:snoc $acc $t)))
        ($o $acc)))))

(= (skill:templates-unchecked $lib $min-support)
   (let* (((Library $live $withdrawn) $lib)
          ($tmpls (skill:distinct-templates $live)))
     (foldl-atom $tmpls () $acc $t
       (let* (($ids (skill:template-ids $live $t))
              ($cnt (size-atom $ids)))
         (if (>= $cnt $min-support)
           (learn:snoc $acc (Supported $t $cnt $ids))
           $acc)))))

(= (skill:templates $lib $min-support)
   (if (and (skill:library? $lib) (and (skill:closed $min-support) (learn:order $min-support)))
     (if (< $min-support 2)
       InvalidSupportThreshold
       (skill:templates-unchecked $lib $min-support))
     Malformed))

(= (skill:supported-entry? $min-support $entry)
   (case $entry
     (((Supported (Template $weights) $cnt $ids)
       (if (and (learn:exact $weights)
                (and (learn:order $cnt)
                     (and (>= $cnt $min-support) (== (get-metatype $ids) Expression))))
         (and (== (size-atom $ids) $cnt)
              (== (size-atom (unique-atom $ids)) $cnt))
         False))
      ($other False))))

(= (skill:bank? $bank)
   (if (skill:closed $bank)
     (case $bank
       (((TemplateBank $min-support $entries)
         (if (and (learn:order $min-support)
                  (and (>= $min-support 2) (== (get-metatype $entries) Expression)))
           (if (foldl-atom $entries True $ok $e (and $ok (skill:supported-entry? $min-support $e)))
             (let* (($ts (map-atom $entries $e (case $e (((Supported $t $c $ids) $t) ($o Bad)))))
                    ($all-ids (foldl-atom $entries () $acc $e
                                (case $e (((Supported $t $c $ids) (union-atom $acc $ids)) ($o $acc))))))
               (and (== (size-atom (unique-atom $ts)) (size-atom $ts))
                    (== (size-atom (unique-atom $all-ids)) (size-atom $all-ids))))
             False)
           False))
        ($other False)))
     False))

(= (skill:prepare-bank $lib $min-support)
   (if (and (skill:library? $lib) (and (skill:closed $min-support) (learn:order $min-support)))
     (if (< $min-support 2)
       InvalidSupportThreshold
       (TemplateBank $min-support (skill:templates-unchecked $lib $min-support)))
     Malformed))

(= (skill:provenance $lib $tmpl)
   (if (and (skill:library? $lib) (skill:closed $tmpl))
     (case $tmpl
       (((Template $weights)
         (if (learn:exact $weights)
           (let (Library $live $withdrawn) $lib
             (Provenance (Live (skill:template-ids $live $tmpl))
                         (Withdrawn (skill:template-ids $withdrawn $tmpl))))
           Malformed))
        ($other Malformed)))
     Malformed))

; Specialize a learned linear operator (Template (w1 ... wk)) onto a
; new prefix with fresh seeds and a fresh affine offset c0, requiring
; at least min-checks overdetermined check equations verified by learn:check.
(= (skill:specialize-template $tmpl $prefix $min-checks)
   (if (and (skill:closed $tmpl)
            (and (skill:closed $prefix)
                 (and (learn:exact $prefix)
                      (and (skill:closed $min-checks) (learn:order $min-checks)))))
     (if (< $min-checks 1)
       InvalidCheckMargin
       (case $tmpl
         (((Template $weights)
           (if (not (learn:exact $weights))
             Malformed
             (let* (($k (size-atom $weights))
                    ($n (size-atom $prefix)))
               (if (< $n (+ $k (+ 1 $min-checks)))
                 Insufficient
                 (let* (($init (learn:slice $prefix 0 $k))
                        ($c0 (- (index-atom $prefix $k) (learn:dot $weights $init)))
                        ($rule (Recurrence $init (cons-atom $c0 $weights))))
                   (if (== (learn:check $rule $prefix) Fits)
                     (Specialized $tmpl (Candidate $prefix $rule))
                     Mismatch))))))
          ($other Malformed))))
     Malformed))

(= (skill:weights-less $wa $wb)
   (if (== $wa ()) False
     (let* ((($a $ra) (decons-atom $wa))
            (($b $rb) (decons-atom $wb)))
       (if (< $a $b) True
         (if (> $a $b) False
           (skill:weights-less $ra $rb))))))

(= (skill:match-better $a $b)
   (let* (((Matched (Template $wa) $ra $ca $ia $fa) $a)
          ((Matched (Template $wb) $rb $cb $ib $fb) $b)
          ($ka (size-atom $wa))
          ($kb (size-atom $wb)))
     (if (< $ka $kb) True
       (if (> $ka $kb) False
         (if (> $ca $cb) True
           (if (< $ca $cb) False
             (skill:weights-less $wa $wb)))))))

(= (skill:best-match $matches)
   (let ($first $rest) (decons-atom $matches)
     (foldl-atom $rest $first $best $cur
       (if (skill:match-better $cur $best) $cur $best))))

; Transfer from a multi-source library onto a new prefix.
; Two affine recurrences of orders k1, k2 <= max-k agree for all n >= 0 iff
; they agree on the first 2*max-k + 1 terms; checking cmp-n = max(horizon,
; 2*max-k + 1 - L) makes competing-forecast detection algebraically exact.
(= (skill:transfer-entries $supported $prefix $min-checks $horizon)
   (let $raw-matches
     (foldl-atom $supported () $acc $sup
       (case $sup
         (((Supported $t $cnt $ids)
           (case (skill:specialize-template $t $prefix $min-checks)
             (((Specialized $t2 (Candidate $p $rule))
               (learn:snoc $acc (RawMatch $t $rule $cnt $ids)))
              ($other $acc))))
          ($bad $acc))))
     (if (== $raw-matches ())
       (Abstain NoMatchingTemplate $prefix)
       (let* (($max-k (foldl-atom $raw-matches 0 $mk $m
                        (case $m
                          (((RawMatch (Template $w) $r $c $ids)
                            (let $k (size-atom $w) (if (> $k $mk) $k $mk)))
                           ($o $mk)))))
              ($eq-steps (- (+ (* 2 $max-k) 1) (size-atom $prefix)))
              ($cmp-n (if (> $horizon $eq-steps) $horizon $eq-steps))
              ($scored (map-atom $raw-matches $m
                         (case $m
                           (((RawMatch $t $rule $cnt $ids)
                             (Matched $t $rule $cnt $ids (learn:forecast $rule $prefix $cmp-n)))
                            ($o Malformed)))))
              ((Matched $t0 $r0 $c0 $i0 $f0) (car-atom $scored))
              ($all-agree (foldl-atom $scored True $ok $m
                            (and $ok
                                 (case $m
                                   (((Matched $t $r $c $ids $f) (== $f $f0))
                                    ($o False)))))))
         (if (not $all-agree)
           (let $entries
             (map-atom $scored $m
               (case $m
                 (((Matched $t $rule $cnt $ids $f)
                   (Forecast $t $rule (learn:slice $f 0 $horizon) (Provenance $cnt $ids)))
                  ($o Malformed))))
             (Competing $prefix $entries))
           (let* (((Matched $bt $br $bc $bi $bf) (skill:best-match $scored))
                  ($agreeing (map-atom $scored $m
                               (case $m
                                 (((Matched $t $r $c $ids $f) (Supported $t $c $ids))
                                  ($o Malformed))))))
             (case (skill:admit (Candidate $prefix $br))
               (((Hypothesis $hp $hr $hmod)
                 (Transferred (Hypothesis $hp $hr $hmod)
                              $bt
                              (Provenance $bc $bi)
                              $agreeing
                              (learn:slice $bf 0 $horizon)))
                ($bad (Refused $bad))))))))))

(= (skill:transfer-from $bank $prefix $min-checks $horizon)
   (if (and (skill:bank? $bank)
            (and (skill:closed $prefix)
                 (and (learn:exact $prefix)
                      (and (skill:closed $min-checks)
                           (and (learn:order $min-checks)
                                (and (skill:closed $horizon) (learn:order $horizon)))))))
     (if (< $min-checks 1)
       InvalidCheckMargin
       (if (< $horizon 1)
         InvalidHorizon
         (let (TemplateBank $min-sup $supported) $bank
           (skill:transfer-entries $supported $prefix $min-checks $horizon))))
     Malformed))

(= (skill:transfer $lib $prefix $min-support $min-checks $horizon)
   (if (and (skill:library? $lib)
            (and (skill:closed $prefix)
                 (and (learn:exact $prefix)
                      (and (skill:closed $min-support)
                           (and (learn:order $min-support)
                                (and (skill:closed $min-checks)
                                     (and (learn:order $min-checks)
                                          (and (skill:closed $horizon) (learn:order $horizon)))))))))
     (if (< $min-support 2)
       InvalidSupportThreshold
       (if (< $min-checks 1)
         InvalidCheckMargin
         (if (< $horizon 1)
           InvalidHorizon
           (skill:transfer-entries (skill:templates-unchecked $lib $min-support)
                                   $prefix $min-checks $horizon))))
     Malformed))

(= (skill:transfer-hypothesis $res)
   (if (== (get-metatype $res) Variable)
     Malformed
     (case $res
       (((Transferred $hyp $tmpl $prov $agreeing $forecast) $hyp)
        ($other $other)))))

; Conservative combined policy: prefer direct independent fit when discover
; finds a unique exact rule on the prefix; fall back to multi-source transfer
; only when independent discovery is Unresolved.
(= (skill:discover-or-transfer-from $bank $prefix $limit $min-checks $horizon)
   (if (and (skill:bank? $bank)
            (and (skill:closed $prefix)
                 (and (learn:exact $prefix)
                      (and (skill:closed $limit)
                           (and (learn:order $limit)
                                (and (skill:closed $min-checks)
                                     (and (learn:order $min-checks)
                                          (and (skill:closed $horizon) (learn:order $horizon)))))))))
     (if (< $min-checks 1)
       InvalidCheckMargin
       (if (< $horizon 1)
         InvalidHorizon
         (case (skill:fit $prefix $limit)
           (((Candidate $p $rule)
             (case (skill:admit (Candidate $p $rule))
               (((Hypothesis $hp $hr $hmod)
                 (Direct (Hypothesis $hp $hr $hmod) (learn:forecast $hr $hp $horizon)))
                ($bad (Refused $bad)))))
            (Unresolved
              (let (TemplateBank $min-sup $supported) $bank
                (skill:transfer-entries $supported $prefix $min-checks $horizon)))
            ($other $other)))))
     Malformed))

(= (skill:discover-or-transfer $lib $prefix $limit $min-support $min-checks $horizon)
   (if (and (skill:library? $lib)
            (and (skill:closed $prefix)
                 (and (learn:exact $prefix)
                      (and (skill:closed $limit)
                           (and (learn:order $limit)
                                (and (skill:closed $min-support)
                                     (and (learn:order $min-support)
                                          (and (skill:closed $min-checks)
                                               (and (learn:order $min-checks)
                                                    (and (skill:closed $horizon) (learn:order $horizon)))))))))))
     (if (< $min-support 2)
       InvalidSupportThreshold
       (if (< $min-checks 1)
         InvalidCheckMargin
         (if (< $horizon 1)
           InvalidHorizon
           (case (skill:fit $prefix $limit)
             (((Candidate $p $rule)
               (case (skill:admit (Candidate $p $rule))
                 (((Hypothesis $hp $hr $hmod)
                   (Direct (Hypothesis $hp $hr $hmod) (learn:forecast $hr $hp $horizon)))
                  ($bad (Refused $bad)))))
              (Unresolved
                (skill:transfer-entries (skill:templates-unchecked $lib $min-support)
                                        $prefix $min-checks $horizon))
              ($other $other))))))
     Malformed))
