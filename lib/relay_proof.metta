; Fixed arities and a total precedence on a finite constructor signature.
; Unit weights give the ground Knuth-Bendix comparison below.
(= (sp:rank $sig $head $arity)
   (if (== $sig ()) 0
       (let (($name $n) $rest) (decons-atom $sig)
         (if (== $name $head)
             (if (== $arity $n) (size-atom $sig) 0)
             (sp:rank $rest $head $arity)))))

(= (sp:node $t)
   (case (get-metatype $t)
     ((Symbol (Node $t ()))
      (Expression (if (> (size-atom $t) 1)
          (let ($f $xs) (decons-atom $t) (Node $f $xs)) Invalid))
      ($else Invalid))))
(= (sp:weight $sig $t)
   (case (sp:node $t)
     (((Node $f $xs)
        (if (> (sp:rank $sig $f (size-atom $xs)) 0)
            (foldl-atom $xs 1 $total $x
               (let $w (sp:weight $sig $x)
                  (if (and (> $total 0) (> $w 0)) (+ $total $w) 0)))
            0))
      (Invalid 0))))

(= (sp:lex $sig $xs $ys)
   (if (== $xs ()) False
       (let* ((($x $xt) (decons-atom $xs)) (($y $yt) (decons-atom $ys)))
         (if (== $x $y) (sp:lex $sig $xt $yt) (sp:greater $sig $x $y)))))
(= (sp:greater $sig $x $y)
   (let* (($l (sp:weight $sig $x)) ($r (sp:weight $sig $y)))
     (if (or (== $l 0) (== $r 0)) False
       (if (== $l $r)
           (let* (((Node $f $xs) (sp:node $x)) ((Node $g $ys) (sp:node $y)))
             (if (== $f $g) (sp:lex $sig $xs $ys)
                 (> (sp:rank $sig $f (size-atom $xs)) (sp:rank $sig $g (size-atom $ys)))))
           (> $l $r)))))

; Replay is intentionally a different traversal from discovery: descend
; the supplied non-empty numeric path, rebuild one selected argument,
; and carry the other arguments unchanged. No producer closure is run.
(= (sp:replace-arg $xs $i $want $path $from $to)
   (if (== $xs ()) Invalid
     (let ($x $tail) (decons-atom $xs)
       (if (== $i $want)
         (case (sp:edit $x $path $from $to)
           (((Ok $new) (Ok (cons-atom $new $tail)))
            ($else Invalid)))
         (case (sp:replace-arg $tail (+ $i 1) $want $path $from $to)
           (((Ok $rest) (Ok (cons-atom $x $rest)))
            ($else Invalid)))))))
(= (sp:edit $t $path $from $to)
   (if (== $path ()) (if (== $from $t) (Ok $to) Invalid)
     (case (sp:node $t)
       (((Node $f $args)
          (let ($i $next) (decons-atom $path)
             (case (sp:replace-arg $args 1 $i $next $from $to)
                (((Ok $changed) (Ok (cons-atom $f $changed)))
                 ($other Invalid)))))
        ($else Invalid)))))

; A closed article may contain binders. Visiting a bare body as if
; it were a closed argument would reject a perfectly local index.
(= (sp:closed $a)
   (case (scope:generalize $a)
     (((Contextual 0 $term) True) ($other False))))
(= (sp:parent $s $tag $name $literal)
   (> (count (reify (match $s ($tag $name $literal) seen))) 0))
(= (sp:equation $s $law $dir $l $r)
   (case $dir
     ((forward (> (count (reify (match $s (Equation $law $l $r) seen))) 0))
      (backward (> (count (reify (match $s (Equation $law $r $l) seen))) 0))
      ($else False))))

(= (sp:replay $s $sig $proof)
   (case $proof
     (((Start $polarity $id $t)
        (if (and (or (== $polarity Pos) (== $polarity Neg))
                 (and (> (sp:weight $sig $t) 0) (sp:parent $s $polarity $id $t)))
            (Claim $polarity $t) Invalid))
      ((Rewrite $prior $law $dir $path $from $to $next)
        (case (sp:replay $s $sig $prior)
          (((Claim $polarity $t)
             (if (and (== (get-metatype $path) Expression) (not (== $path ())))
                (if (and (sp:equation $s $law $dir $from $to)
                         (sp:greater $sig $from $to))
                   (if (== (sp:edit $t $path $from $to) (Ok $next))
                       (Claim $polarity $next) Invalid)
                   Invalid)
                Invalid))
           ($other Invalid))))
      ($else Invalid))))

(= (sp:verify $s $sig $proof)
   (if (sp:closed $proof)
      (case $proof
        (((Close $p $q)
           (case (sp:replay $s $sig $p)
             (((Claim Pos $t)
                (if (== (sp:replay $s $sig $q) (Claim Neg $t)) Accepted Rejected))
              ($else Rejected))))
         ($other Rejected)))
      Malformed))
