; Needs --profile extended: module-inventory! is offered there only, and plain
; PeTTa reads it as data.
!(case
   (collapse
     (hyperpose
       ((module-inventory!)
        (module-inventory!)
        (module-inventory!)
        (module-inventory!))))
   ((($a $b $c $d)
      (match $a (module-language petta)
        (match $b (module-language petta)
          (match $c (module-language petta)
            (match $d (module-language petta)
              all-local-space-results-readable)))))))
