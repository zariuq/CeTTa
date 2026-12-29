; Mutation controls for a compiled checker. Preserve the address,
; typed head and normal backtracking of a disabled inference.
!(import! &self str)
; A mutation must identify exactly one transform and one occurrence
; inside it. The receiving signature and every other rule stay fixed.
(= (proof-test:change (typed $body $table) $label $from $to)
   (let* (($start (str:join "" ("\n(transform " (repr $label) " ")))
          (($before $suffix) (str:split $start $body))
          ((cons $clause $more) (str:split "\n" $suffix))
          (($left $right) (str:split $from $clause))
          ($edited (str:join "" ($before $start $left $to $right))))
     (typed (str:join "\n" (cons $edited $more)) $table)))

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
