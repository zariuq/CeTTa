; The receiver checks the exported term or replays an article.
!(import! &self theory)

; Author
!(import! &self article)
(: id (Definition (Pi A (Sort 0) (Pi x A A)) (fn A (Sort 0) (fn x A x))))
(= (prove $application)
   (let (Elaborated $type $term) (type:elaborate $application)
     (article:certify Dependent (quote (has $term $type)) 60000)))

; Measurements
!(include "hint_cost.metta")
!(bind! &q (let (Elaborated $a $x) (type:elaborate (Ref id zero)) (quote (has $x $a))))
!(bind! &article (theory:article (theory:derive Dependent &q 60000)))
!(bind! &shared (let (Evidence $n $q $p $v) (theory:shared Dependent &q 60000) $p))
!(bind! &term (let (Certified DependentProofs $c) (prove (quote (Ref id zero))) $c))

(= (core-samples $q $a $s $term)
   (let* (((has $proof $x $t) $term)
          ($size (hint:size $q)))
     (if (== $q (quote (has $x $t)))
       (hint:report "core"
         ((Sample "export" (hint:size $term)
            (quote (let (Certified DependentProofs $full) (prove (quote (Ref id zero))) $full)) $term)
          (Sample "discover" $size
            (quote (theory:check Dependent &q 60000)) (Checked Dependent))
          (Sample "article" (+ $size (hint:size $a))
            (quote (theory:replay Dependent &q &article 60000)) (Checked Dependent))
          (Sample "shared" (+ $size (hint:size $s))
            (quote (theory:replay Dependent &q &shared 60000)) (Checked Dependent))
          (Sample "term" (hint:size $term)
            (quote (theory:check DependentProofs &term 60000)) (Checked DependentProofs))
          (Sample "from-article" (hint:size $term)
            (quote (let (Certified DependentProofs $c) (article:export Dependent &q &article 60000) $c)) $term)
          (Sample "from-shared" (hint:size $term)
            (quote (let (Certified DependentProofs $c) (article:export Dependent &q &shared 60000) $c)) $term)))
       StatementChanged)))
!(core-samples &q &article &shared &term)

; A fresh reader loads each argument just once before replay.
(= (payloads $q $a $s $t)
   (json:stringify (JsonArray ("inputs"
      (hint:ask (quote (bind! &q (quote $q))))
      (hint:ask (quote (bind! &article (quote $a))))
      (hint:ask (quote (bind! &shared (quote $s))))
      (hint:ask (quote (bind! &term (quote $t))))))))
!(case (system:args) (((emit) (payloads &q &article &shared &term)) ($rest ())))
