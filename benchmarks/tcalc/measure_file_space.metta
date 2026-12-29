; cetta --no-results --lang petta measure_file_space.metta [BINARY]
;   [--size 100000] [--queries 100 | --materialize | --diagonal N | --join K | --guard K | --existence K] [--repeat 3] [--mapped-only] [--perf]
;   [--packer runtime/cetta-pack-space] [--timeout SECONDS]
; Each fresh process pays for loading or validating its input. Measure
; preparation separately. Only the producer of the image needs the TSV.
!(import! &self "process_metrics.metta")

(= (files:record $i) (format-args "item\tkey{}\tvalue{}\n" ($i $i)))
(= (files:fact $i) (format-args "(item key{} value{})\n" ($i $i)))
(= (files:numbered $render $width)
   (if (== $width 0) $render (|-> ($i) ($render (bench:digits $i $width)))))
(= (files:line $plain $width $same)
   (if (== $same 0) (files:numbered (if $plain files:fact files:record) $width)
       (|-> ($i)
         (let* (($id (bench:digits $i $width))
                ($right (if (< $i $same) "key" "other"))
                ($shape (if $plain "(item key{} {}{})\n" "item\tkey{}\t{}{}\n")))
           (format-args $shape ($id $right $id))))))
(= (files:input $plain $n $digits $same $groups)
   (if (== $groups 0)
       (bench:text 0 $n (files:line $plain $digits $same))
       (let $form (if $plain "(item key{} value{})\n" "item\tkey{}\tvalue{}\n")
         (bench:text 0 $n (|-> ($i) (format-args $form ((% $i $groups) $i)))))))

; A bucket of m records supplies m*m ordered pairs, including the
; diagonal. Exactly n mod k buckets contain one extra record.
(= (files:joined $n $k)
   (let* (($extra (% $n $k))
          ($base (/ (- $n $extra) $k)))
     ((Join (+ (* $n $base) (* $extra (+ $base 1)))))))

(= (files:key $n $j) (- (- $n 1) (% (* 7919 $j) $n)))

(= (files:pack $pack $mode $rows $meta)
   (let* (($path (bench:path $mode))
          ($args (if (== $mode "sf1") ($path "0,1") ("--mork-set" $path)))
          ((Measured "" "" $metrics) (bench:invoke $pack $args () $rows false))
          ((Binary $_name $id $_stamp) $pack))
     (bench:report $pack
       (append $meta ((JsonPair "action" "pack") (JsonPair "mode" $mode)
                      (JsonPair "packer" $id) (JsonPair "bytes" (bench:bytes $path))))
       $metrics)))

(= (files:questions $space $n $count)
   (str:concat
     (bench:text 0 $count
       (|-> ($j) (format-args "!(collapse (match {} (item key{} $v) $v))
!(collapse (match {} (item missing{} $v) $v))
" ($space (files:key $n $j) $space $j))))
     (format-args "!(let $r (collapse (match {} (item $x $y) yes)) (size-atom $r))\n" ($space))))

(= (files:expected $lang $n $count)
   (let* (($hit (if (== $lang "petta") "(value{})\n()\n" "[(value{})]\n[()]\n"))
          ($last (if (== $lang "petta") "{}\n" "[{}]\n")))
     (str:concat
       (bench:text 0 $count (|-> ($j) (format-args $hit ((files:key $n $j)))))
       (format-args $last ($n)))))

; A dense pass lends every row twice. The other reading asks for the
; last row first. This opens a gap when the ordered scan starts, so
; the same printed answers exercise both forms of the position map.
(= (files:material $n $digits)
   (let* (($tokens (bench:text 0 $n (|-> ($i)
              (let $name (bench:digits $i $digits)
                (format-args "(item key{} value{}) " ($name $name))))))
          ($items (str:trim $tokens)))
     (format-args "({})" ($items))))

(= (files:traversal $space $lang $last $tuple $ask-first)
   (let* (($read (format-args "!(collapse (get-atoms {}))\n" ($space)))
          ($probe (format-args "!(collapse (match {} (item key{} $v) $v))\n" ($space $last)))
          ($format (if (== $lang "petta") "{}\n" "[{}]\n"))
          ($rows (format-args $format ($tuple)))
          ($found (format-args $format ((format-args "(value{})" ($last))))))
     (if $ask-first
         (Observation "sparse" (str:join "" ($probe $read $read)) (str:join "" ($found $rows $rows)) 3)
         (Observation "sequential" (str:join "" ($read $read $probe)) (str:join "" ($rows $rows $found)) 3))))

(= (files:observation $where $lang $n $scenario)
   (case $scenario
     (((Walk $last $tuple $early) (files:traversal $where $lang $last $tuple $early))
      (Presence
       (let* (($q "!(== () (collapse (match {} (, (item $key $x) (item $key $y)) seen)))
!(== (collapse (match {} (, (item $key $x) (item $key $y)) seen)) ())
!(== () (collapse (match {} (, (item $key $x) (missing $key $y)) seen)))
!(== (collapse (match {} (, (item $key value0) (item $key value0)) seen)) ())
")
              ($answer (if (== $lang "petta") "false\nfalse\ntrue\nfalse\n"
                          "[False]\n[False]\n[True]\n[False]\n")))
         (Observation "join-presence" (format-args $q ($where $where $where $where)) $answer 4)))
      (Guards
       (let* (($q "!(import! &self (library lib_transform))
!(collapse (transform {} (absent (, (item $key $x) (item $key $y))) empty))
!(collapse (transform {} (unique (, (item $key $x) (item $key $y))) (row $key $x $y)))
!(collapse (transform {} (unique (, (item $key value0) (item $key value0))) $key))
!(collapse (transform {} (absent (, (item $key $x) (other $key $y))) empty))
")
              ($answer (if (== $lang "petta") "true\n()\n()\n(key0)\n(empty)\n"
                          "[()]\n[()]\n[()]\n[(key0)]\n[(empty)]\n")))
         (Observation "join-guards" (format-args $q ($where $where $where $where)) $answer 4)))
      ((Join $total)
       (let* (($q "!(let $r (collapse (match {} (, (item $key $left) (item $key $right)) yes)) (size-atom $r))\n")
              ($answer (format-args (if (== $lang "petta") "{}\n" "[{}]\n") ($total))))
         (Observation "join-count" (format-args $q ($where)) $answer 1)))
      ((Equal $k $cells $list)
       (let* (($query (if $list "!(collapse (match {} (item $x $x) $x))\n"
                               "!(let $r (collapse (match {} (item $x $x) yes)) (size-atom $r))\n"))
              ($expected (format-args (if (== $lang "petta") "{}\n" "[{}]\n")
                             ((if $list $cells $k)))))
         (Observation (if $list "diagonal-list" "diagonal-count")
                      (format-args $query ($where)) $expected 1)))
      ($count (Observation "query" (files:questions $where $n $count)
                           (files:expected $lang $n $count) (+ 1 (* $count 2)))))))

(= (files:query $binary $meta $mode $lang $k $scenario $n)
   (let* (($image (bench:path $mode))
          ($source (bench:path "input"))
          ($plain (== $mode "text"))
          ($where (if $plain "&self" "&facts"))
          ((Observation $kind $q $expected $answers) (files:observation $where $lang $n $scenario))
          ($contents (if $plain (str:concat (bench:read $image) $q) $q))
          ($_written (bench:write $source $contents))
          ($cmd (if $plain ("--lang" $lang $source)
                        ("--lang" $lang "--space-file" "facts" $image $source)))
          ((CheckedOutput $out $metrics) (bench:measure $binary $cmd))
          ($_match (bench:require (== $expected $out) (wrong-answer $lang $mode $kind)))
          ($pairs (if (== $kind "query") ((JsonPair "pairs" $scenario)) ())))
     (bench:report $binary
       (append $meta (append $pairs ((JsonPair "action" $kind) (JsonPair "mode" $mode)
                      (JsonPair "lang" $lang) (JsonPair "output" (str:sha256 $out))
                      (JsonPair "trial" $k) (JsonPair "answers" $answers)
                      (JsonPair "bytes" (bench:bytes $image))))) $metrics)))

(= (files:rounds $n $digits)
   (if (== $digits 0)
       (let $queries (bench:option "--queries" 100)
         (if (== $queries 1) (1) (1 $queries)))
       (let* (($last (bench:digits (- $n 1) $digits)) ($tuple (files:material $n $digits)))
         ((Walk $last $tuple false) (Walk $last $tuple true)))))

(= (files:comparisons $k $width)
   (let* (($values (bench:text 0 $k
                    (|-> ($i) (format-args "key{} " ((bench:digits $i $width))))))
          ($items (format-args "({})" ((str:trim $values)))))
     ((Equal $k $items false) (Equal $k $items true))))

(= (files:measure $bins $n $modes $meta $rounds)
   (let $trials (bench:option "--repeat" 3)
     (bench:trials $bins $trials
       (|-> ($k $order)
         (bench:each ("petta" "he")
           (|-> ($lang)
             (bench:each (if (== (% $k 2) 1) $modes (reverse $modes))
               (|-> ($mode)
                 (bench:each $rounds
                   (|-> ($count)
                     (bench:each $order
                       (|-> ($b) (files:query $b $meta $mode $lang $k $count $n)))))))))))))

(= (bench:work $bins)
   (let* (($n (bench:option "--size" 100000))
          ($mapped (bench:option "--mapped-only" false))
          ($modes (if $mapped ("sf1" "mork") ("text" "sf1" "mork")))
          ($pack (bench:binary (bench:option "--packer" "runtime/cetta-pack-space")))
          ($walk (bench:option "--materialize" false))
          ($same (bench:option "--diagonal" 0))
          ($joined (bench:option "--join" 0))
          ($guard (bench:option "--guard" 0))
          ($_probe (bench:require (or (== $guard 0) (and (== $joined 0) (> $n 1)))
                                  (guard-needs-several-rows-and-no-join)))
          ($presence (bench:option "--existence" 0))
          ($_shape (bench:require (or (== $presence 0) (== (+ $joined $guard) 0))
                                  (incompatible-presence $presence)))
          ($groups (+ (+ $joined $guard) $presence))
          ($numbered (or $walk (> $same 0)))
          ($_groups (bench:require (and (<= $groups $n) (or (== $groups 0) (not $numbered)))
                                  (incompatible-join $groups $n)))
          ($_walk (bench:require (or (not $walk) (and (> $n 1) (== $same 0)))
                                (materialization-needs-several-rows-and-no-diagonal)))
          ($_ok (bench:require (or (and (== $groups 0) (not $numbered))
                                  (== (bench:option "--queries" none) none))
                              (queries-only-in-point-mode)))
          ($_size (bench:require (<= $same $n) (too-many-equal-rows $same $n)))
          ($digits (if $numbered (str:byte-length (repr (- $n 1))) 0))
          ($rounds (if (> $presence 0) (Presence)
                      (if (> $guard 0) (Guards)
                         (if (> $groups 0) (files:joined $n $groups)
                             (if (> $same 0) (files:comparisons $same $digits) (files:rounds $n $digits))))))
          ($rows (files:input false $n $digits $same $groups))
          ($meta (append ((JsonPair "size" $n) (JsonPair "records" (str:sha256 $rows)))
                         (if (> $groups 0) ((JsonPair "groups" $groups))
                             (if (> $same 0) ((JsonPair "diagonal" $same)) ()))))
          (done (files:pack $pack "sf1" $rows $meta))
          (done (files:pack $pack "mork" $rows $meta))
          ($_raw (if $mapped () (bench:write (bench:path "text") (files:input true $n $digits $same $groups)))))
     (files:measure $bins $n $modes $meta $rounds)))

!(bench:run ("--size" "--queries" "--mapped-only" "--materialize" "--diagonal" "--join" "--guard" "--existence" "--packer"))
