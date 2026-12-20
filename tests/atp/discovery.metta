; Laws of discovery in lib_atp: one match over clause, orientation and
; occurrence atoms finds the superposition inferences, one over literal atoms
; the resolution inferences, and each passes its check.  Each law prints one
; (pass NAME) or (fail NAME); the gate counts passes.

; Under --lang he, transform runs natively only for the space that imported
; lib_transform first, so this program imports it before lib_atp.
!(import! &self (library lib_transform))
!(import! &self (library lib_atp))

(= (law $name $holds)
   (if $holds (println! (pass $name)) (println! (fail $name))))

; Precedence f > g > h > q > r > b > a; every weight 1.
(= (order) (kbo 1 1 () (f g h q r b a)))

; The children of the superpositions from E into T.
(= (children $space $e $t)
   (collapse (let (superposition $e2 $t2 $d $p $i $child) (atp:superpositions $space $e $t)
               $child)))
; Every inference found is accepted by its check.
(= (all-accepted $space $found)
   (foldl-atom $found True $ok $inference
     (if $ok (== (atp:check-found $space $inference) accept) False)))
(= (size-of $list) (size-atom $list))

; Clauses are numbered from 1 in the order they are indexed.
!(bind! &s (new-space))
!(atp:start-search &s (order) atp:oldest-first)
!(atp:index &s ((pos (eq (f $x) (g $x)))))   ; 1
!(atp:index &s ((neg (q (f a)))))            ; 2
!(atp:index &s ((neg (q $y))))               ; 3
!(atp:index &s ((neg (q (h a)))))            ; 4
!(atp:index &s ((neg (r (f (f a))))))        ; 5
!(atp:index &s ((neg (q (f a) (f a)))))      ; 6
!(atp:index &s ((pos (q (g a)))))            ; 7

!(law one-inference-into-subterm
   (== (children &s 1 2) (((neg (q (g a)))))))
!(law found-substitution-instantiates-equation
   (== (collapse (let (superposition $e $t $d $p $instance $c) (atp:superpositions &s 1 2)
                   $instance))
       ((eq (f a) (g a)))))
!(law nothing-into-variable-position (== (children &s 1 3) ()))
!(law nothing-into-other-symbol (== (children &s 1 4) ()))
!(law nothing-upwards (== (children &s 1 7) ()))
!(let $found (children &s 1 5)
   (law both-nested-positions
     (if (== (size-of $found) 2)
         (if (atp:member? ((neg (r (g (f a))))) $found)
             (atp:member? ((neg (r (f (g a))))) $found)
             False)
         False)))
!(let $found (children &s 1 6)
   (law one-inference-per-position
     (if (== (size-of $found) 2)
         (if (atp:member? ((neg (q (g a) (f a)))) $found)
             (atp:member? ((neg (q (f a) (g a)))) $found)
             False)
         False)))
!(let $found (collapse (atp:superpositions &s $e $t))
   (law every-superposition-found-is-accepted
     (if (== (size-of $found) 6) (all-accepted &s $found) False)))

; Resolution.
!(bind! &r (new-space))
!(atp:start-search &r (order) atp:oldest-first)
!(atp:index &r ((pos (p $x)) (pos (s $x))))          ; 1
!(atp:index &r ((neg (p a)) (neg (s b))))            ; 2
!(atp:index &r ((neg (p (f $z))) (pos (p $z))))      ; 3
!(atp:index &r ((pos (k a))))                        ; 4
!(atp:index &r ((neg (k b))))                        ; 5

!(let $found (collapse (let (resolution $i $j $l $m $atom $child) (atp:resolutions &r 1 2) $child))
   (law both-resolvents-found
     (if (== (size-of $found) 2)
         (if (atp:member? ((pos (s a)) (neg (s b))) $found)
             (atp:member? ((pos (p b)) (neg (p a))) $found)
             False)
         False)))
!(law nothing-between-different-atoms
   (== (collapse (atp:resolutions &r 4 5)) ()))
!(law nothing-between-same-signs
   (== (collapse (atp:resolutions &r 1 4)) ()))
!(let $found (collapse (atp:resolutions &r $i $j))
   (law every-resolution-found-is-accepted
     (if (== (size-of $found) 5) (all-accepted &r $found) False)))
