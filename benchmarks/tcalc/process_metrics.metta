; Shared driver for checked process measurements. The measured program runs
; in its own process. Parsing options, building inputs and checking answers
; stay outside its counters. Only a complete, successful capture can report.
!(import! &self proc)
!(import! &self system)
!(import! &self str)
!(import! &self fs)
!(import! &self json)
!(bind! &bench:dir (new-state none))
!(bind! &bench:config (new-state ()))
!(bind! &bench:environment (new-state ()))

(= (bench:path $leaf) (str:join "/" ((get-state &bench:dir) $leaf)))
(= (bench:clean)
   (case (get-state &bench:dir)
     ((none ())
      ($dir
       (let* (($_files (map-atom ("time" "counts" "order.json" "job.tcalc" "input" "text" "sf1" "mork") $name
                        (let $path (bench:path $name)
                          (if (fs:exists $path) (fs:remove $path) ()))))
              ($result (fs:remove-directory $dir))
              ($_clear (change-state! &bench:dir none)))
         $result)))))

(= (bench:fail $why)
   (let* (($_clean (bench:clean))
          ($_err (system:write stderr (str:join "" ("benchmark: " (repr $why) "\n"))))
          ($_exit (system:exit 1)))
     (empty)))

(= (bench:require $ok $why) (if $ok () (bench:fail $why)))
(= (bench:checked $effect)
   (if (== $effect ()) () (bench:fail $effect)))

(= (bench:positive $s)
   (if (and (> (str:byte-length $s) 0) (and (str:is-all-in digit $s)
            (< (str:byte-length $s) 19))) (> (str:string->number $s) 0) false))
(= (bench:timeout $arg)
   (case (str:split "." $arg)
     ((($sec) (if (bench:positive $sec) (* 1000 (str:string->number $sec))
                (bench:fail (expected-positive-seconds $arg))))
      (($sec $frac)
       (if (and (and (> (str:byte-length $sec) 0) (str:is-all-in digit $sec))
                (and (str:is-all-in digit $frac) (<= (str:byte-length $frac) 3)))
           (let $n (str:string->number
                     (str:concat $sec (str:byte-slice (str:concat $frac "000") 0 3)))
             (if (> $n 0) $n (bench:fail (expected-positive-seconds $arg))))
           (bench:fail (expected-milliseconds-or-coarser $arg))))
      ($_ (bench:fail (expected-positive-seconds $arg))))))

(= (bench:workers $args $acc)
   (if (== $args ()) (Workers (reverse $acc) ())
       (let ($v $tail) (decons-atom $args)
         (if (bench:positive $v)
             (bench:workers $tail (cons-atom (str:string->number $v) $acc))
             (Workers (reverse $acc) $args)))))

(= (bench:arguments $allowed $args $opts $bins)
   (if (== $args ()) (Run $opts (if (== $bins ()) ("./cetta") (reverse $bins)))
       (let ($key $more) (decons-atom $args)
         (if (not (str:starts-with $key "--"))
             (bench:arguments $allowed $more $opts (cons-atom $key $bins))
             (if (not (is-member $key $allowed)) (bench:fail (unknown-option $key))
                 (case $key
                   (("--workers"
                     (let (Workers $workers $tail) (bench:workers $more ())
                       (if (== $workers ()) (bench:fail (expected-workers))
                           (bench:arguments $allowed $tail (cons-atom ($key $workers) $opts) $bins))))
                    ($other
                     (if (is-member $other ("--perf" "--mapped-only" "--materialize"))
                         (bench:arguments $allowed $more (cons-atom ($key true) $opts) $bins)
                         (if (== $more ()) (bench:fail (missing-value $key))
                             (let* ((($v $rest) (decons-atom $more))
                                    ($value
                                      (case $key
                                        (("--packer" $v) ("--article" $v) ("--expect" $v) ("--program" $v) ("--reader" $v)
                                         ("--timeout" (bench:timeout $v))
                                         ($_ (if (bench:positive $v) (str:string->number $v)
                                                (bench:fail (expected-positive-integer $key $v))))))))
                               (bench:arguments $allowed $rest (cons-atom ($key $value) $opts) $bins))))))))))))

(= (bench:lookup $key $pairs $default)
   (if (== $pairs ()) $default
       (let (($k $v) $rest) (decons-atom $pairs)
         (if (== $key $k) $v (bench:lookup $key $rest $default)))))
(= (bench:option $key $default) (bench:lookup $key (get-state &bench:config) $default))

; Pass a clean environment to each child. Only the measured case chooses
; the CeTTa settings. Keep the hardware counter format independent of locale.
(= (bench:env)
   (cons-atom ("LC_ALL" "C")
     (collapse
       (let ($name $value) (superpose (system:environ))
         (if (or (str:starts-with $name "CETTA_") (== $name "LC_ALL"))
             (empty) ($name $value))))))

(= (bench:read $path)
   (case (fs:read-text-result $path 0 raw)
     ((("ok" $text) $text) ($_ (bench:fail (cannot-read $path))))))
(= (bench:write $path $text) (bench:checked (fs:write $path $text)))
(= (bench:bytes $path)
   (case (fs:metadata $path follow)
     (((fs:info regular $n $_id) $n) ($_ (bench:fail (missing-file $path))))))
(= (bench:stamp $path)
   (let* ((($tag $fields) (decons-atom (fs:stat $path follow)))
          ($_exists (bench:require (== (size-atom $fields) 12) (missing-file $path)))
          (($_mode $_links $_uid $_gid $size $_read $mod $change $_block $_blocks $id $_dev) $fields))
     (Stamp $size $mod $change $id)))
(= (bench:binary $path)
   (let* (($_len (bench:bytes $path))
          ($file (fs:canonical-path $path))
          ($stamp (bench:stamp $file))
          ($hash (str:sha256 (bench:read $file))))
     (Binary $file $hash $stamp)))
(= (bench:current (Binary $file $id $stamp))
   (bench:require (== $stamp (bench:stamp $file)) (changed-executable $id)))

(= (bench:directory)
   (let* (($root (system:getenv-or-default "TMPDIR" (system:cwd)))
          ($dir (str:join "" ($root "/cetta-measure-" (repr (system:getpid))
                              "-" (repr (system:monotonic-ns)))))
          ($_create (bench:checked (fs:make-directory $dir 448))))
     (change-state! &bench:dir $dir)))

(= (bench:run $keys)
   (let* (($argv (map-atom (system:args) $symbol (str:concat $symbol "")))
          ($allowed (append ("--perf" "--repeat" "--timeout") $keys)))
     (if (or (is-member "--help" $argv) (is-member "-h" $argv))
         (system:write stdout
           (str:join "" ("Arguments: [BINARY ...] [OPTIONS]\nOptions: "
                         (str:join " " $allowed)
                         "\nCounts are positive integers. Timeouts are in seconds.\n")))
         (bench:run-with $allowed $argv))))

(= (bench:run-with $allowed $argv)
   (let* (((Run $opts $paths) (bench:arguments $allowed $argv () ()))
          ($_opt (change-state! &bench:config $opts))
          ($_env (change-state! &bench:environment (bench:env)))
          ($_created (bench:directory))
          ($bins (map-atom $paths $p (bench:binary $p)))
          ($results (collapse (bench:work $bins)))
          ($_done (bench:require (== $results (done)) (unexpected-completion $results))))
     (bench:checked (bench:clean))))

; Return elapsed process CPU and peak KiB as well as a monotonic wall
; interval that includes starting the command and collecting its output.
(= (bench:counter $event $text)
   (let* (($lines (str:split "\n" $text))
          ($counts (collapse
                 (let* (($line (superpose $lines))
                        ((cons $v (cons $_units (cons $name $_more))) (str:split "," $line)))
                   (if (== $name $event) $v (empty))))))
     (case $counts
       ((($count)
         (if (bench:positive $count) (JsonPair $event (str:string->number $count))
             (bench:fail (unavailable-counter $event))))
        ($_ (bench:fail (missing-counter $event)))))))

(= (bench:usage $before $after $hardware)
   (let* ((($real $user $sys $rss) (str:split-whitespace (bench:read (bench:path "time"))))
          ($base ((JsonPair "seconds" (/ (- $after $before) 1000000000))
                  (JsonPair "user" (str:string->number $user))
                  (JsonPair "system" (str:string->number $sys))
                  (JsonPair "peak_kib" (str:string->number $rss)))))
     (if $hardware
         (let $counters (bench:read (bench:path "counts"))
           (append $base ((bench:counter "instructions:u" $counters)
                          (bench:counter "cycles:u" $counters))))
         $base)))

(= (bench:capture $result $allow-report $expected)
   (case $result
     (((proc:result (proc:exited $expected) proc:normal $out $err
         (proc:capture $a $a $b $b proc:eof proc:eof (proc:input $n $n)))
       (if (or $allow-report (== $err "")) (Text $out $err)
           (bench:fail (unexpected-diagnostic $err))))
      ((proc:result $term $cause $_out $detail $capture)
       (bench:fail (incomplete $term $cause $detail $capture)))
      ($failure (bench:fail (cannot-start $failure))))))

(= (bench:invoke $target $args $settings $stdin $allow-report)
   (bench:invoke-expect $target $args $settings $stdin $allow-report 0))

(= (bench:invoke-expect $target $args $settings $stdin $allow-report $expected)
   (let* (((Binary $file $_hash $_stamp) $target)
          ($_before (bench:current $target))
          ($hardware (bench:option "--perf" false))
          ($cmd (append ("time" "-q" "-f" "%e %U %S %M" "-o" (bench:path "time") "--" $file) $args))
          ($argv (if $hardware
                     (append ("perf" "stat" "-x," "-e" "instructions:u,cycles:u"
                              "-o" (bench:path "counts") "--") $cmd)
                     $cmd))
          ($env (append $settings (get-state &bench:environment)))
          ($options ((env $env) (timeout-ms (bench:option "--timeout" 0)) (stdin $stdin)))
          ($start (system:monotonic-ns))
          ($result (proc:run $argv $options))
          ($end (system:monotonic-ns))
          ((Text $out $err) (bench:capture $result $allow-report $expected))
          ($_after (bench:current $target)))
     (Measured $out $err (bench:usage $start $end $hardware))))

(= (bench:measure $binary $args)
   (let (Measured $out "" $metrics) (bench:invoke $binary $args () "" false)
     (CheckedOutput $out $metrics)))

(= (bench:report (Binary $_file $identity $_stamp) $fields $metrics)
   (let* (($object (JsonObject (cons-atom (JsonPair "binary" $identity) (append $fields $metrics))))
          ($text (json:stringify $object))
          ($_json (bench:require (== (get-type $text) String) (invalid-measurement)))
          ($_line (bench:checked (system:write stdout (str:concat $text "\n")))))
     done))

; Run callbacks sequentially. Every call must finish exactly once.
(= (bench:each $items $fn)
   (if (== $items ()) done
       (let* ((($item $rest) (decons-atom $items))
              (done ($fn $item)))
         (bench:each $rest $fn))))
(= (bench:trials $bins $trials $fn) (bench:trial $bins $trials $fn 1))
(= (bench:trial $bins $trials $fn $k)
   (if (> $k $trials) done
       (let done ($fn $k $bins)
         (bench:trial (reverse $bins) $trials $fn (+ $k 1)))))

(= (bench:digits $n $digits)
   (let $name (str:concat "000000000000000000" (repr $n))
     (str:byte-slice $name (- (str:byte-length $name) $digits) (str:byte-length $name))))

; Balanced concatenation keeps intermediate text linear at each level.
(= (bench:text $first $end $render)
   (let $n (- $end $first)
     (if (< $n 2) (if (== $n 1) ($render $first) "")
         (let $middle (+ $first (/ (- $n (% $n 2)) 2))
           (str:concat (bench:text $first $middle $render)
                       (bench:text $middle $end $render))))))
