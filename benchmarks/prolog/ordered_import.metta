; Time cold imports under the same ordered observation. Check the full
; stream independently of the timed count. Rotate the first process.
!(import! &self proc)
!(import! &self system)
!(import! &self str)
!(import! &self fs)

(= (load:fail $error)
   (let $message (system:write stderr (str:concat (repr $error) "\n"))
     (system:exit 1)))

(= (load:argv $route $native $petta $file)
   (case $route
     ((direct ($native "--lang" "petta@1.0.6" $file))
      (swi (let $sh (str:concat $petta "/run.sh")
             ("sh" $sh $file "--silent")))
      (prolog (let $main (str:concat $petta "/src/main.pl")
                ($native "--lang" "prolog" "--profile" "swi" $main "--" $file "--silent"))))))

(= (load:run $argv)
   (case (proc:run $argv ())
     (((proc:result (proc:exited 0) proc:normal $out ""
          (proc:capture $bytes $bytes 0 0 proc:eof proc:eof (proc:input 0 0)))
       $out)
      ((proc:result $status $reason $out $err $capture)
       (load:fail (failed $argv $status $reason $err $capture)))
      ($other (load:fail $other)))))

; The file and the independently read, ordered output have separate
; digests. A count alone cannot detect duplication or reordering.
(= (load:library $digest)
   (case $digest
     (("721ae934885496fcf6ebc7f34892ae7ae0642fa953a64399cacc34cbe2eeb786"
       (library 0 "true\n769\n" "217993e64053e628b4e2930265998c3ac8a3b9fed9433dbca9fc13f2bce4733d"))
      ("32bdd6f73edaae271d507ab4fc0b35af0a36374f299a18db2498dfa276e233d7"
       (library 1 "true\n590\n" "2578d1dfb70a250f7ba7ad028f3435e301b894725b67311d19203d52247f5427"))
      ("fcda537967912546b85931949b512d0f92863f46087305687bdc88328b59ea34"
       (library 2 "true\n292\n" "614d586af5a76b51a26ed133a7fd3384ce97f32e08e50b7634c7ff415e1f7565"))
      ("df3a5e371e6e1e5803977aefe24f21afd53422b504a9400326ae96e690b2052d"
       (library 3 "true\n108\n" "706ba3e3508a402371577bddf41cc486deffd1fb987bdc026defb0ca549247c1"))
      ("da122e1792ddaa359e82d344bba31b091e98df3ca38e9defecf7ad846601dd47"
       (library 4 "true\n262\n" "e04b85af25429a37c56660fa3b737898d92a6cd4d3cf5dd5b29f8bc41f5be1ea"))
      ("3ab20d0550deacd6dfb152afed24e7e5c49f98bf6eb41aa7edb0fb20903a7de3"
       (library 5 "true\n138\n" "4b571537a2a1b7b72de91d9c5717bcd42ee95dfab3584f29cb0c92f4d1db1127"))
      ("b487c83fc3487cffe0ddf495b5e460e8148bbe89f053b3a9e307add96e4780e2"
       (library 6 "true\n30\n" "1a3aede60ad494ea47745ebc4e5b37171cdff2363e609c922bd0739e82c829e7"))
      ("a20020c7501c30e5444c907d29e1fa90a056094ef1bf7a5fc51e27074c1963c0"
       (library 7 "true\n110\n" "45e8995fd2f6eac0bc38afbcc21349fd14b9964174646b03b02049b60a9152b2"))
      ($other (load:fail (unexpected-library $other))))))

(= (load:check $route $native $petta $rows $expected)
   (let* (($argv (load:argv $route $native $petta $rows))
          ($stream (load:run $argv))
          ($digest (str:sha256 $stream)))
     (if (== $digest $expected)
         True (load:fail (wrong-order-or-content $route $digest)))))

(= (load:measure $part $route $native $petta $count $expected)
   (let* (($argv (load:argv $route $native $petta $count))
          ($start (system:monotonic-ns))
          ($answer (load:run $argv))
          ($end (system:monotonic-ns)))
     (if (== $answer $expected)
       (let $row (elapsed-ns $part $route (- $end $start))
         (system:write stdout (str:concat (repr $row) "\n")))
       (load:fail (wrong-count $route $answer)))))

(= (load:compare $native $petta $dir)
   (let* (($input (fs:read-text (str:concat $dir "/input.metta")))
          ($rows (str:concat $dir "/rows.metta"))
          ($count (str:concat $dir "/count.metta"))
          ((library $part $answer $expected) (load:library (str:sha256 $input)))
          ($direct (load:check direct $native $petta $rows $expected))
          ($swi (load:check swi $native $petta $rows $expected))
          ($prolog (load:check prolog $native $petta $rows $expected)))
     (foldl-atom (direct swi prolog swi prolog direct prolog direct swi)
       () $last $route (load:measure $part $route $native $petta $count $answer))))

!(if (== (system:argc) 3)
   (let* (($native (str:symbol->string (system:arg 0)))
          ($petta (str:symbol->string (system:arg 1)))
          ($dir (str:symbol->string (system:arg 2))))
     (load:compare $native $petta $dir))
   (load:fail (usage native-binary petta-root prepared-directory)))
