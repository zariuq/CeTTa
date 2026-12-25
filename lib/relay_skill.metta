; A conjecture is only certified for its observed prefix. A new
; language Space is used for each generated function. Nothing installs
; a global equation, and a tested extrapolation is not an axiom.
!(import! &self learn)
!(import! &self image)
!(import-as! &self probability dm)

(= (skill:fit $prefix $limit)
   (case (learn:discover $prefix $limit)
     (((Recurrence $init $cs) (Candidate $prefix (Recurrence $init $cs)))
      ($open $open))))
(= (skill:admit $idea)
   (case $idea
     (((Candidate $prefix $rule)
        (case (learn:check $rule $prefix)
          ((Fits
            (let* (($source (learn:generate $rule))
                   ($module (module:install $source)))
              (Hypothesis $prefix $rule $module)))
           ($bad (Refused $bad)))))
      ($other (Refused $other)))))
(= (skill:evidence (Hypothesis $prefix $rule $module)) (Candidate $prefix $rule))
(= (skill:query (Hypothesis $prefix $rule $module) $index)
   (if (learn:order $index)
      (module:query $module (quote (sequence $index)))
      BadIndex))
(= (skill:image (Hypothesis $prefix $rule $module)) (image:pack (module:inspect $module)))

; A new observation can contradict the forecast without falsifying
; the previously observed prefix. The older source remains available.
(= (skill:revise (Hypothesis $prefix $rule $module) $y)
   (if (dm:exact $y)
     (let (Answers ($guess)) (skill:query (Hypothesis $prefix $rule $module) (size-atom $prefix))
       (let $new (learn:snoc $prefix $y)
         (if (== $guess $y)
           (Continues (Hypothesis $new $rule $module))
           (Counterexample (size-atom $prefix) $guess $y (Observations $new)))))
     Malformed))

; Create a working copy from the evidence, not from externally
; supplied executable code. Compiling it keeps the original module
; available for comparison. Check new values before installing.
(= (skill:prepare $hyp)
   (case (skill:evidence $hyp)
     (((Candidate $seq $rule)
        (if (== (learn:check $rule $seq) Fits)
          (new $local
            (let* (($doc (learn:generate $rule))
                   ($_ (foldl-atom (cdr-atom $doc) () $u (Record $r) (add-atom $local $r)))
                   ($code (quote (method:prepare (fn n (sequence n)))))
                   ($f (in $local (run $code))))
              (Procedure $local $f)))
          Rejected))
      ($other Rejected))))
(= (skill:apply (Procedure $local $f) $n)
   (if (learn:order $n) (in $local (App $f $n)) BadIndex))
(= (skill:stats (Procedure $local $f)) (method:stats $f))
