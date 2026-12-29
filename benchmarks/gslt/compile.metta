; Warm file-to-Transform compilation in one CeTTa process. Each reading
; includes file access and parsing. Check full results outside the timer.
!(import! &self "../../tests/gslt/declarations.metta")
!(import! &self (library list))
!(import! &self fs)
!(import! &self str)
!(import! &self system)

(= (timing:fail $what)
   (let $_ (system:write stderr (format-args "Cannot compare {}\n" ($what)))
     (system:exit 1)))

(= (timing:compile shared $file $entry)
   (gslt:compile-transform $file $entry LNil))
(= (timing:compile declarations $file $entry)
   (observed:from-value $file $entry))

(= (timing:sample $route $file $entry $expected)
   (let* (($start (system:monotonic-ns))
          ($program (timing:compile $route $file $entry))
          ($elapsed (- (system:monotonic-ns) $start)))
     (if (== $expected $program) $elapsed
         (timing:fail (different-program $route $file $entry)))))

(= (timing:pair $file $entry $expected $order)
   (let ($a $b) (map-atom $order $route (timing:sample $route $file $entry $expected))
     (if (== (car-atom $order) shared) ($a $b) ($b $a))))

(= (timing:median-us $pairs $index)
   (let $sorted (list:sort-numbers (map-atom $pairs $pair (index-atom $pair $index)))
     (if (== (size-atom $sorted) 5)
         (floor-math (/ (index-atom $sorted 2) 1000))
         (timing:fail missing-sample))))

(= (timing:case $parser $file $entry)
   (case (gslt:project-module-text $parser (fs:read-text $file) $entry)
     (((gslt:module-read declared (Declared $source-rules $source-frames $code))
       (let* (($expected (gslt:compile-transform $file $entry LNil))
              ((Compiled $rules $frames $_code) $expected)
              ($_count (if (== (observed:count $code) ($source-rules $source-frames 0))
                          yes (timing:fail (different-count $file $entry))))
              ($_warm (timing:pair $file $entry $expected (declarations shared)))
              ($pairs (map-atom (0 1 2 3 4) $i
                       (timing:pair $file $entry $expected
                         (if (== (% $i 2) 0) (shared declarations) (declarations shared)))))
              ($shared (timing:median-us $pairs 0))
              ($declared (timing:median-us $pairs 1)))
         (system:write stdout
           (format-args "{} {} {} {} {} {}\n" ($file $entry $rules $frames $shared $declared)))))
      ($_ (timing:fail (no-native-projection $file $entry))))))

!(let* (((gslt:parser $parser) (gslt:module-parser))
        ($_title (system:write stdout "file theory rules frames entry_us from_value_us\n"))
        ($_cases (case (system:args)
          ((() (map-atom (("tests/gslt/Dispatch.module" "Gate")
                          ("examples/oslf/Deliveries.module" "Mail")
                          ("examples/oslf/Rounds.module" "Capacity")
                          ("langdef/relay/Dependent.module" "Core"))
                 $row (let ($path $theory) $row (timing:case $parser $path $theory))))
           (($file $entry) (timing:case $parser (str:concat $file "") (str:concat $entry "")))
           ($_ (timing:fail "expected a module path and a theory name")))))
        ($_closed (langdef:close-authored-parser $parser)))
   (system:exit 0))
!(system:exit 2)
