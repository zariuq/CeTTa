; Run the independent translation with a fresh output directory per input.
; Both the status and the verdict line must agree with the table.
!(import! &self proc)
!(import! &self fs)
!(import! &self system)
!(import! &self str)
!(import! &self "../statements/changes.metta")

(= (mm0:last $text)
   (car-atom (reverse (str:split "\n" (str:trim $text)))))
(= (mm0:reported $status $out $err)
   (case $status
     ((0 (if (str:starts-with (mm0:last $out) "ACCEPT: stock mm0-c and licenses verified") "accept" unexpected))
      (1 (if (str:starts-with (mm0:last $err) "REJECT:") "reject" unexpected))
      (2 (if (str:starts-with (mm0:last $err) "DECLINE:") "decline" unexpected))
      ($other (failed $other)))))

(= (mm0:check $exe $base $work ($file $_q $_role $_ver $_math $_436 $_437 $_native $_computed $want $_split $_reason))
   (let* (($path (str:concat "files/" $file))
          ($dir (str:join "/" ($work $file)))
          (() (fs:make-directory $dir 448))
          ($result (proc:run ($exe "--natops" "--verify-mmb" $base $path $dir) ())))
     (case $result
       (((proc:result (proc:exited $rc) proc:normal $out $err
            (proc:capture $n $n $m $m proc:eof proc:eof (proc:input 0 0)))
         (let $observed (mm0:reported $rc $out $err)
           (if (== $want $observed) right ($file $want $observed))))
        ((proc:result $term $cause $_out $_err $capture) ($file incomplete $term $cause $capture))
        ($other ($file $other))))))

!(test (let* ((($exe $base $work) (map-atom (system:args) $arg (str:concat $arg "")))
              ((cons $_header $entries) (rows (fs:read-lines "controls.tsv"))))
         (tally (map-atom $entries $r (mm0:check $exe $base $work $r))))
       (24 ()))
