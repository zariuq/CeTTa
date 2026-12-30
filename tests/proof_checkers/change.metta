; Mutation controls for a compiled checker. Preserve the address,
; typed head and normal backtracking of a disabled inference.
!(import! &self str)
(= (proof-test:disable $body $label)
   (let* (($start (str:join "" ("\n(transform " (repr $label) " ")))
          (($before $suffix) (str:split $start $body))
          ((cons $clause $more) (str:split "\n" $suffix))
          (($head $result) (str:split " (make (run " $clause))
          ((cons $frame $_rest) (str:split " " $result))
          ($replacement (str:join "" ($before $start $head " (make (failed " $frame ")))"))))
     (str:join "\n" (cons $replacement $more))))
(= (without-inferences (typed $body $table) $names)
   (case $names
     ((() (typed $body $table))
      ((cons $name $more)
       (let $less (proof-test:disable $body $name)
         (without-inferences (typed $less $table) $more))))))

; The declaration writer emits one complete inference per line. Require
; exactly one occurrence of the designated name for each mutation.
(= (without-inferences (inferences $body) $names)
   (case $names
     ((() (inferences $body))
      ((cons $name $more)
       (let* (($head (str:join "" ("\n(infer " $name " ")))
              (($before $suffix) (str:split $head $body))
              ((cons $_line $after) (str:split "\n" $suffix))
              ($less (str:join "\n" (cons $before $after))))
         (without-inferences (inferences $less) $more))))))
