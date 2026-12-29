; End-to-end reader and native type generation, including process startup.
; Measure only the OSLF invocation. Check the image after each measurement.
!(import! &self (library list))
!(import! &self fs)
!(import! &self json)
!(import! &self proc)
!(import! &self str)
!(import! &self system)

(= (reading:fail $what)
   (let $_ (system:write stderr (format-args "native image benchmark failed on {}\n" ($what)))
     (system:exit 1)))

(= (reading:source $n)
   (let $terms (map-atom (list:range $n) $i (format-args "C{} . |- : A;" ($i)))
     (str:join "\n" ("Module Rows { Theory Rows() { Types { A; } Terms {"
                     (str:join "\n" $terms) "} } theory Rows() }"))))

(= (reading:program $oslf $path $expected)
   (let* (($begin (system:monotonic-ns))
          ($run (proc:run ($oslf "--ntt" $path) ()))
          ($elapsed (- (system:monotonic-ns) $begin)))
     (case $run
       (((proc:result (proc:exited 0) proc:normal $out ""
           (proc:capture $n $n 0 0 proc:eof proc:eof (proc:input 0 0)))
         (let* (($image (json:parse $out))
                ($heads (json:array-items (json:get $image "constructors")))
                ($labels (map-atom $heads $c (json:get $c "head")))
                ($checked (if (== $expected relay)
                            (and (== (json:get $image "theory") "Core")
                              (and (> (size-atom (json:array-items (json:get $image "judgments"))) 0)
                                   (> (size-atom (json:array-items (json:get $image "inferences"))) 0)))
                            (== $expected $labels))))
           (if $checked ((size-atom $heads) $n $elapsed) (reading:fail $path))))
        ($_ (reading:fail $path))))))

(= (reading:bench $oslf $path $expected $case)
   (let* (($samples (map-atom (1 2 3) $i (reading:program $oslf $path $expected)))
          (($terms $bytes $_time) (car-atom $samples))
          ($times (msort (map-atom $samples $row (index-atom $row 2))))
          ($us (floor-math (/ (index-atom $times 1) 1000))))
     (system:write stdout (format-args "{} {} {} {}\n" ($case $terms $bytes $us)))))

(= (reading:main $oslf)
   (let* (($base (system:getenv-or-default "TMPDIR" (str:concat (system:runtime-root) "/runtime")))
          ($dir (format-args "{}/oslf-read-{}-{}" ($base (system:getpid) (system:monotonic-ns))))
          ($path (str:concat $dir "/Rows.module")))
     (case (fs:make-directory $dir 448)
       ((() (let* (($_title (system:write stdout "module constructors bytes median_us\n"))
                   ($_rows (map-atom (40 80 160 320) $n
                     (let* (($_save (fs:write $path (reading:source $n)))
                            ($names (map-atom (list:range $n) $i (format-args "C{}" ($i)))))
                       (reading:bench $oslf $path $names Rows))))
                   ($_file (fs:remove $path))
                   ($_dir (fs:remove-directory $dir)))
              (reading:bench $oslf "langdef/relay/Dependent.module" relay Dependent)))
        ($_ (reading:fail $dir))))))

!(case (system:args)
   ((($bin) (reading:main (str:symbol->string $bin)))
    ($_ (reading:fail "expected the OSLF executable"))))
