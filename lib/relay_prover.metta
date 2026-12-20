!(import! &self relay_proof)

; An occurrence is a selected subterm, a path for replay, and a
; function which plugs a term back into that one position. Paths start
; at 1 for the first argument. The predicate itself is never selected.

(= (sp:prepend $rev $ys)
   (foldl-atom $rev $ys $tail $x (cons-atom $x $tail)))

(= (sp:fields $term $plug)
   (if (== (get-metatype $term) Expression)
       (if (== $term ()) (fail)
           (let ($head $args) (decons-atom $term)
             (sp:scan (cons-atom $head ()) $args 1 $plug)))
       (fail)))

(= (sp:scan $rev $xs $i $plug)
   (if (== $xs ()) (fail)
       (let ($x $tail) (decons-atom $xs)
         (amb
           (let $replace (fn hole ($plug (sp:prepend $rev (cons-atom hole $tail))))
             (amb
               (if (== (get-metatype $x) Variable) (fail)
                   (At (cons-atom $i ()) $x $replace))
               (let (At $path $node $inner) (sp:fields $x $replace)
                 (At (cons-atom $i $path) $node $inner))))
           (sp:scan (cons-atom $x $rev) $tail (+ $i 1) $plug)))))

(= (sp:positions $term) (sp:fields $term (fn whole whole)))

; Search supplies no substitutions: the current occurrence is part
; of the pattern sent to the equation Space.
(= (sp:offers $s $subterm)
   (amb
     (match $s (Equation $law $subterm $to) (Use $law forward $to))
     (match $s (Equation $law $to $subterm) (Use $law backward $to))))

(= (sp:discover $s $sig $proof $literal)
   (if (> (sp:weight $sig $literal) 0)
     (let* (((At $where $from $plug) (sp:positions $literal))
            ((Use $law $direction $to) (sp:offers $s $from)))
       (if (sp:greater $sig $from $to)
          (let $next ($plug $to)
             (Derived $next (Rewrite $proof $law $direction $where $from $to $next)))
          (fail)))
     (fail)))

; A policy receives a candidate, not authority to replace its proof.
; Keeping every legal successor enumerates all decreasing reductions
; of these two ground unit literals. Not a complete first-order prover.
(= (sp:keep $side $before $after) True)
(= (sp:positive $side $before $after) (== $side Pos))

(= (sp:advance $s $sig $policy $polarity $t $proof)
   (let (Derived $next $new) (sp:discover $s $sig $proof $t)
      (if ($policy $polarity $t $next)
          (if (== (sp:replay $s $sig $new) (Claim $polarity $next))
              (Proved $next $new) (fail))
          (fail))))

(= (sp:join $s $sig $policy (Proved $a $left) (Proved $b $right))
   (if (== $a $b)
       (let $proof (Close $left $right)
          (if (== (sp:verify $s $sig $proof) Accepted) $proof (fail)))
       (amb (sp:join $s $sig $policy
               (sp:advance $s $sig $policy Pos $a $left) (Proved $b $right))
            (sp:join $s $sig $policy (Proved $a $left)
               (sp:advance $s $sig $policy Neg $b $right)))))

(= (sp:search $s $sig $policy)
   (let* (((Proved $a $left)
           (match $s (Pos $i $p) (Proved $p (Start Pos $i $p))))
          ((Proved $b $right)
           (match $s (Neg $j $q) (Proved $q (Start Neg $j $q)))))
     (sp:join $s $sig $policy (Proved $a $left) (Proved $b $right))))
