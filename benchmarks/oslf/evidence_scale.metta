; A fixed Transform program is shared by all timed runs. The compiler
; mode discovers evidence per invocation. Replay uses a single image.
; Generate the expected terminal multiset independently, including returned
; binders. Reverse the order of the team sizes on alternate repetitions.

!(import! &self (library list))
!(import! &self fs)
!(import! &self proc)
!(import! &self str)
!(import! &self system)

!(bind! &scale:dir (new-state ()))
!(bind! &scale:reference (new-state ()))
!(bind! &scale:compiler (new-state false))
!(bind! &scale:idle (new-state 0))

(= (scale:usage)
   "usage: evidence_scale.metta PROGRAM [--compiler] [--kind sealed|clocks|counters|counted|guarded|reversed|fields] [--idle N] [--groups G] [--items N] [--workers W ...] [--repeat R] [--include-legacy]\n       evidence_scale.metta HOST --planning SIZE BUDGET WORKERS PAIRS\n")

(= (scale:file $name) (str:join "/" ((get-state &scale:dir) $name)))

(= (scale:remove $path)
   (if (fs:exists $path) (fs:remove $path) ()))

(= (scale:clean)
   (case (get-state &scale:dir)
     ((() ())
      ($d (let* (($_a (scale:remove (scale:file "jobs.tcalc")))
                 ($_b (scale:remove (scale:file "order.json"))))
            (fs:remove-directory $d))))))

(= (scale:fail $message)
   (let* (($_clean (scale:clean))
          ($_log (system:write stderr (format-args "oslf benchmark: {}\n" ($message)))))
     (system:exit 1)))

(= (scale:positive $word $min)
   (let $text (str:symbol->string $word)
     (case (str:string->number $text)
       (((Error $_c $_m) (scale:fail (scale:usage)))
        ($v (if (and (>= $v $min) (== $v (floor-math $v)))
               (floor-math $v)
               (scale:fail (scale:usage))))))))

(= (scale:widths $words $found)
   (case $words
     ((() ($found ()))
      ((cons $w $rest)
       (if (str:starts-with $w "--") ($found $words)
           (scale:widths $rest (cons-atom (scale:positive $w 2) $found)))))))

(= (scale:options $words $kind $g $n $r $widths $serial)
   (case $words
     ((() ($kind $g $n $r (if $serial (cons-atom 1 $widths) $widths)))
      ((cons --kind (cons $k $rest))
       (if (or (or (== $k sealed) (scale:staged $k))
               (or (== $k clocks) (or (== $k counters) (== $k counted))))
           (scale:options $rest $k $g $n $r $widths $serial)
           (scale:fail (scale:usage))))
      ((cons --compiler $rest)
       (let $_ (change-state! &scale:compiler true)
         (scale:options $rest $kind $g $n $r $widths $serial)))
      ((cons --idle (cons $x $rest))
       (let $_ (change-state! &scale:idle (scale:positive $x 0))
         (scale:options $rest $kind $g $n $r $widths $serial)))
      ((cons --groups (cons $x $rest))
       (scale:options $rest $kind (scale:positive $x 2) $n $r $widths $serial))
      ((cons --items (cons $x $rest))
       (scale:options $rest $kind $g (scale:positive $x 1) $r $widths $serial))
      ((cons --repeat (cons $x $rest))
       (scale:options $rest $kind $g $n (scale:positive $x 1) $widths $serial))
      ((cons --workers $tail)
       (let ($ws $rest) (scale:widths $tail ())
         (if (== $ws ()) (scale:fail (scale:usage))
             (scale:options $rest $kind $g $n $r (sort $ws) $serial))))
      ((cons --include-legacy $rest) (scale:options $rest $kind $g $n $r $widths true))
      ($_ (scale:fail (scale:usage))))))

(= (scale:rule sealed)
   "(transform deliver (take (queued $route $payload (x. (@apply $k x)))) (make (returned $route (@apply $k $payload))))")
(= (scale:rule clocks)
   "(transform tick (take (clock $route $id)) (make (done $route $id)))")
(= (scale:rule counters)
   "(transform bump (take (increment $scope) (counter $scope $n)) (make (counter $scope (succ $n))))")
(= (scale:rule counted)
   "(transform bump (take (increment $scope) (counter $scope $n)) (count 1 (v. (counter $scope v))) (make (counter $scope (succ $n))))")

(= (scale:job sealed $i $j)
   ((format-args "(queued g{} p{} (value. (seal. (pair value seal))))" ($i $j))
    (format-args "(returned g{} (seal. (pair p{} seal)))" ($i $j))))
(= (scale:job clocks $i $j)
   ((format-args "(clock g{} p{})" ($i $j))
    (format-args "(done g{} p{})" ($i $j))))

(= (scale:flatten $xs) (foldl-atom $xs () $acc $row (append $acc $row)))

(= (scale:messages $kind $routes $items)
   (let* (($pairs (scale:flatten (map-atom $routes $i
                    (map-atom $items $j (scale:job $kind $i $j)))))
          ($inputs (map-atom $pairs $p (car-atom $p)))
          ($outputs (map-atom $pairs $p (index-atom $p 1))))
     ($inputs $outputs)))

(= (scale:counters $routes $items)
   (let* (($final (foldl-atom $items "zero" $x $_ (format-args "(succ {})" ($x))))
          ($inputs (map-atom $routes $i
                     (let $copies (map-atom $items $_ (format-args "(increment g{})" ($i)))
                       (format-args "(counter g{} zero)\n{}" ($i (str:join "\n" $copies))))))
          ($outputs (map-atom $routes $i (format-args "(counter g{} {})" ($i $final)))))
     ($inputs $outputs)))

(= (scale:staged $k) (or (== $k guarded) (or (== $k reversed) (== $k fields))))

(= (scale:stages $kind $items)
   (let* (($template (if (== $kind fields)
              "(transform advance{} (take (stage $key {})) (absent (stop $key)) (make (stage $key {})))"
              "(transform advance{} (take (stage{} $key)) (absent (stop $key)) (make (stage{} $key)))"))
          ($order (if (== $kind reversed) (reverse $items) $items)))
     (str:join "\n" (map-atom $order $i (format-args $template ($i $i (+ $i 1)))))))

(= (scale:guarded $kind $routes $n)
   (if (== $kind fields)
       ((map-atom $routes $i (format-args "(stage g{} 0)" ($i)))
        (map-atom $routes $i (format-args "(stage g{} {})" ($i $n))))
       ((map-atom $routes $i (format-args "(stage0 g{})" ($i)))
        (map-atom $routes $i (format-args "(stage{} g{})" ($n $i))))))

(= (scale:workload $kind $g $n)
   (let* (($items (list:range $n))
          ($routes (list:range $g))
          ($rules (if (scale:staged $kind) (scale:stages $kind $items) (scale:rule $kind)))
          (($inputs $outputs) (if (scale:staged $kind) (scale:guarded $kind $routes $n)
                               (if (or (== $kind counters) (== $kind counted)) (scale:counters $routes $items)
                                   (scale:messages $kind $routes $items))))
          ($idle (map-atom (list:range (get-state &scale:idle)) $i
                   (format-args "(transform skip{} (take (idle{} $x)) (make (reply{} $x)))" ($i $i $i))))
          ($head "(step one)(space multiset)(observe outcomes)(budget 100000000)"))
     ((str:join "\n" ($head $rules (str:join "\n" $inputs) (str:join "\n" $idle)))
      (format-args "(outcome {})" ((str:join " " (msort $outputs)))))))

(= (scale:write $path $data)
   (case (fs:write $path $data)
     ((() ()) ($_ (scale:fail "could not write an input file")))))

(= (scale:capture $result)
   (case $result
     (((proc:result (proc:exited 0) proc:normal $out $err
         (proc:capture $oc $oc $ec $ec proc:eof proc:eof (proc:input 0 0)))
       ($out $err))
      ((proc:result $status $_cause $_out $err $_details)
       (scale:fail (format-args "OSLF {} {}" ($status $err))))
      ($_ (scale:fail "could not run OSLF")))))

(= (scale:prepare $oslf $source)
   (let* (($base (system:getenv-or-default "TMPDIR" (str:concat (system:runtime-root) "/runtime")))
          ($d (format-args "{}/oslf-scale-{}-{}" ($base (system:getpid) (system:monotonic-ns)))))
     (case (fs:make-directory $d 448)
       ((() (let* (($_d (change-state! &scale:dir $d))
                   ($path (scale:file "jobs.tcalc"))
                   ($_src (scale:write $path $source)))
              (if (get-state &scale:compiler) ()
                  (let ($proof $_info) (scale:capture (proc:run ($oslf "--ntt" $path) ()))
                    (scale:write (scale:file "order.json") $proof)))))
        ($_ (scale:fail "could not create the working directory"))))))

(= (scale:team $w $g $text)
   (let $msg (index-atom (str:split "\n" $text) (if (> (get-state &scale:idle) 0) 1 0))
     (scale:parse-team $w $g $msg)))

(= (scale:parse-team $w $g $msg)
   (if (== $w 1)
       (if (str:starts-with $msg "oslf: checked terminating prefix") 1
           (scale:fail "the serial run declined its evidence"))
       (case (str:split-whitespace $msg)
         ((("oslf:" "checked" "terminating" "prefix" "for" "final" "outcomes"
            $groups "independent" "groups," "team" $actual)
           (let $team (str:string->number (car-atom (str:split ")" $actual)))
             (if (and (== $groups (format-args "({}" ($g))) (and (>= $team 2) (<= $team $w)))
                 $team (scale:fail "the partition or team size changed"))))
          ($_ (scale:fail (format-args "expected parallel execution, received {}" ($msg))))))))

(= (scale:compare $w $text)
   (if (== $w 1) ()
       (case (get-state &scale:reference)
         ((() (let $_stored (change-state! &scale:reference $text) ()))
          ($first (if (== $text $first) () (scale:fail "different worker outputs")))))))

(= (scale:check $out $expected $states)
   (case (str:split "\n" $out)
     ((($_policy $outcome $summary "")
       (if (== $outcome $expected)
           (case (parse $summary)
             (((explored (states $count) (work $work) (finished true) (cycle false))
               (if (and (== $count $states) (<= $work 100000000)) $work
                   (scale:fail "state count or work allowance changed")))
              ($_ (scale:fail "search did not finish acyclically"))))
           (scale:fail "wrong terminal multiset")))
      ($_ (scale:fail "expected exactly one outcome")))))

(= (scale:commands $program $w)
   (if (get-state &scale:compiler)
       ($program "--quiet" "--lang" "tcalc" "--oslf-schedule" "-j"
                 (format-args "{}" ($w)) (scale:file "jobs.tcalc"))
       ($program "--run" (scale:file "jobs.tcalc") (scale:file "order.json")
                 (format-args "threads={}" ($w)))))

(= (scale:field $text $name)
   (case (str:split $name $text)
      ((($_prefix $tail) (str:string->number (car-atom (str:split-whitespace $tail))))
       ($_ (scale:fail (format-args "missing diagnostic {}" ($name)))))))

(= (scale:sample $oslf $g $n $w $expected)
   (let* (($args (scale:commands $oslf $w))
          ($start (system:monotonic-ns))
          ($result (proc:run $args ()))
          ($end (system:monotonic-ns))
          (($out $err) (scale:capture $result))
          ($states (+ 1 (* $g $n)))
          ($work (scale:check $out $expected $states))
          ($team (scale:team $w $g $err))
          ($planning (scale:field $err "planning="))
          ($probes (scale:field $err "indexed="))
          ($skipped (scale:field $err "skipped="))
          ($_exact (if (== $work (scale:field $err "execution=")) () (scale:fail "work receipt mismatch")))
          ($_same (scale:compare $w $out)))
     (sample $w $team $states $work $planning $probes $skipped (- $end $start))))

(= (scale:ms $ns)
   (let* (($us (round-math (/ $ns 1000)))
          ($fraction (% $us 1000))
          ($padding (if (< $fraction 10) "00" (if (< $fraction 100) "0" ""))))
     (format-args "{}.{}{}" ((floor-math (/ $us 1000)) $padding $fraction))))

(= (scale:row $samples $w $repeats)
   (let* (($rows (collapse (let (sample $w $team $states $work $planning $probes $skipped $ns) (superpose $samples)
                            ($team $states $work $planning $probes $skipped $ns))))
          (($team $states $work $planning $probes $skipped $_) (car-atom $rows))
          ($times (msort (map-atom $rows $row (index-atom $row 6))))
          ($last (- $repeats 1))
          ($mid (floor-math (/ $repeats 2)))
          ($median (/ (+ (index-atom $times $mid) (index-atom $times (- $last $mid))) 2)))
     (if (== (size-atom $times) $repeats)
         (format-args "{} {} {} {} {} {} {} {} {} {}"
           ($w $team $states $work $planning $probes $skipped (scale:ms $median)
            (scale:ms (car-atom $times)) (scale:ms (index-atom $times $last))))
         (scale:fail "missing measurement"))))

(= (scale:run $oslf ($kind $g $n $r $widths))
   (let* ((($source $expected) (scale:workload $kind $g $n))
          ($_ready (scale:prepare $oslf $source))
          ($order (scale:flatten (map-atom (list:range $r) $i
                    (if (== (% $i 2) 0) $widths (reverse $widths)))))
          ($samples (map-atom $order $w (scale:sample $oslf $g $n $w $expected)))
          ($_clean (scale:clean))
          ($rows (map-atom $widths $w (scale:row $samples $w $r))))
     (system:write stdout
       (format-args "{}, {} groups of {}, {} idle rules, {} runs each\nrequested team states work planning indexed skipped median_ms min_ms max_ms\n{}\n"
         ($kind $g $n (get-state &scale:idle) $r (str:join "\n" $rows))))))

; A single starting occurrence keeps the reference graph small even
; at a generous allowance. In the last family the same key owns both
; competing senders. A shared stop blocks their runtime firings while
; discovery must still reason over the candidate key assignments.
(= (scale:bounded idle $ids)
   (str:join "\n" (cons-atom "(step one)(lane east 0)" (map-atom $ids $i
      (format-args "(transform skip{} (take (other{} $k)) (make (done $k)))" ($i $i))))))
(= (scale:bounded chain $ids)
   (str:join "\n" (cons-atom "(step one)(lane east 0)" (map-atom (reverse $ids) $i
      (format-args "(transform go{} (take (lane $k {})) (absent (stop $k)) (make (lane $k {})))"
                   ($i $i (+ $i 1)))))))
(= (scale:bounded race $ids)
   (str:join "\n" (cons-atom "(step one)(lane east 0)" (map-atom $ids $i
      (format-args "(transform race{} (take (lane $k 0)) (make (won $k {})))" ($i $i))))))
(= (scale:bounded keys $ids)
   (let $one "(step one)(stop)(transform race (take (job $k $x) (slot $k)) (absent (stop)) (make (done $k $x)))"
     (str:join "\n" (cons-atom $one (map-atom $ids $i
       (format-args "(job k{} a)(job k{} b)(slot k{})" ($i $i $i)))))))

(= (scale:timed $host $w $b $mode)
   (let* (($path (scale:file "jobs.tcalc"))
          ($args ($host "--quiet" "--lang" "tcalc" $mode "-j" (format-args "{}" ($w))
                       "--profile" (format-args "budget={}" ($b)) $path))
          ($start (system:monotonic-ns))
          ($result (proc:run $args ()))
          ($elapsed (- (system:monotonic-ns) $start))
          (($out $err) (scale:capture $result)))
     ($out $err $elapsed)))

(= (scale:execution $text)
   (let $last (index-atom (reverse (str:split "\n" $text)) 1)
     (case (parse $last)
       (((explored (states $_) (work $w) (finished $done) (cycle $_cyclic)) ($w $done))
        ($_ (scale:fail "missing explored summary"))))))

(= (scale:compare-cost ($result $err $ns) ($other $_ $ref-ns) $b)
   (let* (($inspections (scale:field $err "planning="))
          ($execution (scale:field $err "execution="))
          ($prefix (+ (scale:field $err "parallel=") (scale:field $err "prefix=")))
          ($staged (+ $prefix (scale:field $err "residual=")))
          ($regular (scale:field $err "ordinary="))
          ($lost (scale:field $err "discarded="))
          (($reported $done) (scale:execution $result))
          (($ref-work $ref-done) (scale:execution $other))
          ($limited (> (size-atom (str:split "planning limit=" $err)) 1))
          ($checked (> (size-atom (str:split "checked terminating" $err)) 1))
          ($status (if $checked "checked" (if $limited "limited" "ordinary")))
          ($paid (and (== $reported $execution) (== $execution (+ $staged $regular))))
          ($valid (and (<= $execution $b) (and (<= $ref-work $b) (<= $lost $execution))))
          ($same (or (> $lost 0) (== $result $other))))
     (if (and $paid (and $valid $same))
         (($status $inspections $execution $regular $lost $done $ref-work $ref-done) $ns $ref-ns)
         (scale:fail "inconsistent work receipt or changed reference fallback"))))

(= (scale:pair $host $w $b $i)
   (if (== (% $i 2) 0)
       (let $a (scale:timed $host $w $b "--oslf-schedule")
          (scale:compare-cost $a (scale:timed $host $w $b "--no-oslf-schedule") $b))
       (let $r (scale:timed $host $w $b "--no-oslf-schedule")
          (scale:compare-cost (scale:timed $host $w $b "--oslf-schedule") $r $b))))

(= (scale:median-ms $times)
   (let* (($xs (msort $times))
          ($last (- (size-atom $xs) 1))
          ($mid (floor-math (/ (size-atom $xs) 2))))
     (scale:ms (/ (+ (index-atom $xs $mid) (index-atom $xs (- $last $mid))) 2))))

(= (scale:budget-row $host $n $b $w $r $kind)
   (let* (($source (scale:bounded $kind (list:range $n)))
          ($_ready (scale:prepare $host $source))
          ($pairs (map-atom (list:range $r) $i (scale:pair $host $w $b $i)))
          ($_clean (scale:clean))
          ($row (car-atom (car-atom $pairs)))
          (($status $p $work $ordinary $lost $done $base $before) $row)
          ($ms (scale:median-ms (map-atom $pairs $pair (index-atom $pair 1))))
          ($ref-ms (scale:median-ms (map-atom $pairs $pair (index-atom $pair 2))))
          ($stable (foldl-atom $pairs true $ok $pair (and $ok (== $row (car-atom $pair))))))
     (if $stable
         (format-args "{} {} {} {} {} {} {} {} {} {} {}"
           ($kind $status $p $work $ordinary $lost $done $base $before $ms $ref-ms))
         (scale:fail "inconsistent repeated planning results"))))

(= (scale:budget $host $n $b $w $r)
   (let* (($_mode (change-state! &scale:compiler true))
          ($rows (map-atom (idle chain race keys) $kind (scale:budget-row $host $n $b $w $r $kind))))
     (system:write stdout
       (format-args "{} declarations or keys, budget {}, workers {}, {} pairs each\nkind status planning work ordinary discarded finished ref_work ref_finished auto_ms ref_ms\n{}\n"
         ($n $b $w $r (str:join "\n" $rows))))))

!(case (system:args)
   (((--help) (system:write stdout (scale:usage)))
    ((-h) (system:write stdout (scale:usage)))
    (($_oslf --help) (system:write stdout (scale:usage)))
    (($host --planning $n $b $w $r)
     (scale:budget (str:symbol->string $host) (scale:positive $n 2) (scale:positive $b 1)
                   (scale:positive $w 1) (scale:positive $r 1)))
    ((cons $oslf $args) (scale:run (str:symbol->string $oslf)
                          (scale:options $args sealed 8 32 5 (2 4 8) false)))
    ($_ (scale:fail (scale:usage)))))
