; A fixed Transform program and evidence file are shared by all timed runs.
; Generate the expected terminal multiset independently, including returned
; binders. Reverse the order of the team sizes on alternate repetitions.

!(import! &self (library list))
!(import! &self fs)
!(import! &self proc)
!(import! &self str)
!(import! &self system)

!(bind! &scale:dir (new-state ()))
!(bind! &scale:reference (new-state ()))

(= (scale:usage)
   "usage: evidence_scale.metta OSLF [--kind sealed|clocks] [--groups G] [--items N] [--workers W ...] [--repeat R] [--include-legacy]\n")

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
       (if (or (== $k sealed) (== $k clocks))
           (scale:options $rest $k $g $n $r $widths $serial)
           (scale:fail (scale:usage))))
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

(= (scale:job sealed $i $j)
   ((format-args "(queued g{} p{} (value. (seal. (pair value seal))))" ($i $j))
    (format-args "(returned g{} (seal. (pair p{} seal)))" ($i $j))))
(= (scale:job clocks $i $j)
   ((format-args "(clock g{} p{})" ($i $j))
    (format-args "(done g{} p{})" ($i $j))))

(= (scale:flatten $xs) (foldl-atom $xs () $acc $row (append $acc $row)))

(= (scale:workload $kind $g $n)
   (let* (($items (list:range $n))
          ($pairs (scale:flatten (map-atom (list:range $g) $i
                    (map-atom $items $j (scale:job $kind $i $j)))))
          ($inputs (map-atom $pairs $p (car-atom $p)))
          ($outputs (map-atom $pairs $p (index-atom $p 1)))
          ($head "(step one)(space multiset)(observe outcomes)(budget 100000000)"))
     ((str:join "\n" ($head (scale:rule $kind) (str:join "\n" $inputs)))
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
                   ($_src (scale:write $path $source))
                   (($proof $_info) (scale:capture (proc:run ($oslf "--ntt" $path) ()))))
              (scale:write (scale:file "order.json") $proof)))
        ($_ (scale:fail "could not create the working directory"))))))

(= (scale:team $w $g $msg)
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

(= (scale:sample $oslf $g $n $w $expected)
   (let* (($args ($oslf "--run" (scale:file "jobs.tcalc") (scale:file "order.json")
                         (format-args "threads={}" ($w))))
          ($start (system:monotonic-ns))
          ($result (proc:run $args ()))
          ($end (system:monotonic-ns))
          (($out $err) (scale:capture $result))
          ($states (+ 1 (* $g $n)))
          ($work (scale:check $out $expected $states))
          ($team (scale:team $w $g $err))
          ($_same (scale:compare $w $out)))
     (sample $w $team $states $work (- $end $start))))

(= (scale:ms $ns)
   (let* (($us (round-math (/ $ns 1000)))
          ($fraction (% $us 1000))
          ($padding (if (< $fraction 10) "00" (if (< $fraction 100) "0" ""))))
     (format-args "{}.{}{}" ((floor-math (/ $us 1000)) $padding $fraction))))

(= (scale:row $samples $w $repeats)
   (let* (($rows (collapse (let (sample $w $team $states $work $ns) (superpose $samples)
                            ($team $states $work $ns))))
          (($team $states $work $_) (car-atom $rows))
          ($times (msort (map-atom $rows $row (index-atom $row 3))))
          ($last (- $repeats 1))
          ($mid (floor-math (/ $repeats 2)))
          ($median (/ (+ (index-atom $times $mid) (index-atom $times (- $last $mid))) 2)))
     (if (== (size-atom $times) $repeats)
         (format-args "{} {} {} {} {} {} {}"
           ($w $team $states $work (scale:ms $median)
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
       (format-args "{}, {} groups of {}, {} runs each\nrequested team states work median_ms min_ms max_ms\n{}\n"
         ($kind $g $n $r (str:join "\n" $rows))))))

!(case (system:args)
   (((--help) (system:write stdout (scale:usage)))
    ((-h) (system:write stdout (scale:usage)))
    (($_oslf --help) (system:write stdout (scale:usage)))
    ((cons $oslf $args) (scale:run (str:symbol->string $oslf)
                          (scale:options $args sealed 8 32 5 (2 4 8) false)))
    ($_ (scale:fail (scale:usage)))))
