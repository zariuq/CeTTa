; Two observations of a stream of naturals. A window is all a
; depth-d membership experiment can see of the labelled hyperset
; s = {<head, tail>}. It is not a prefix of unmodified answers.
!(import! &self set)
!(import! &self relay (reverse))
!(import! &self nat)
!(import! &self stream)
!(import! &self stream (Stream))
!(import! &self relation)

(= (stream:window $s $d)
   (if (set:nat $d)
      (case (type:check $s (Stream Nat))
        (((Checked $t) (stream:collect $s $d $d ()))
         ($problem $problem)))
      (Invalid depth)))
(= (stream:collect $s $d $left $seen)
   (if (<= $left 3) (Window $d (reverse $seen))
     (case (stream:tick Nat $s)
       (((Tick $x $rest)
          (let* (($room (- $left 3)) ($v (nat:read $x)))
             (if (== $v Unresolved) (Unresolved label)
                (stream:collect $rest $d $room
                  (cons-atom (if (< $v $room) $v $room) $seen)))))
        ($problem $problem)))))

; A canonical valid window has one number per visible position,
; bounded by the observation depth left for that label.
(= (stream:valid-window $w)
   (if (set:closed $w)
     (case $w
       (((Window $d $xs)
          (if (and (set:nat $d) (== (get-metatype $xs) Expression))
            (and (== (size-atom $xs) (if (== $d 0) 0 (// (- $d 1) 3)))
                 (foldl-atom (set:indices $xs) True $ok $i
                    (let $x (index-atom $xs $i)
                       (if (and $ok (set:nat $x)) (<= $x (- $d (* 3 (+ 1 $i)))) False))))
            False))
        ($other False))) False))

; A finite representative with a shared ordinal dictionary and one
; loop at the unobservable end. Each cell has four nodes: {x},
; {x,tail}, the pair, and the singleton containing that pair.
(= (stream:picture $w)
   (if (stream:valid-window $w)
     (let (Window $d $xs) $w (stream:assemble $xs))
     (Invalid window)))
(= (stream:assemble $xs)
   (let* (($m (foldl-atom $xs 0 $n $x (if (>= $x $n) (+ $x 1) $n)))
          ($n (size-atom $xs)) ($root (+ $m (* 3 $n))) ($end (+ $root $n))
          ($both (map-atom (set:indices $xs) $i ((index-atom $xs $i) (+ $root (+ 1 $i)))))
          ($cells (map-atom (range-atom (- $root $n) $root) $i (cons-atom $i ())))
          ($tail (cons-atom (cons-atom $end ()) ())))
     (relation:entries $m $both (set:cat $cells $tail))))
(= (stream:at-depth $s $d)
   (let $w (stream:window $s $d)
      (case $w
        (((Window $n $xs) (stream:picture $w))
         ($other (Unresolved stream $other))))))
(= (stream:perspective $s) (Perspectives (fn d (stream:at-depth $s d))))

; A later, cheaper distinction may win. The first possible depth
; for position i is 3*(i+1)+1. Stop when that can no longer improve
; the best tested depth. The bound is strict on both sides.
(= (stream:distinguish $left $right $d)
   (if (set:nat $d)
      (case (type:check $left (Stream Nat))
        (((Checked $a)
           (case (type:check $right (Stream Nat))
             (((Checked $b) (stream:scan $left $right 3 (+ 1 $d) (AgreeThrough $d) $left $right 1 1))
              ($error (Unresolved stream $error)))))
         ($error (Unresolved stream $error))))
      (Invalid depth)))
(= (stream:scan $s $t $base $stop $best $old $other $span $remaining)
   (if (>= (+ $base 1) $stop) $best
     (case ((stream:tick Nat $s) (stream:tick Nat $t))
       ((((Tick $x $u) (Tick $y $v))
          (let* (($a (nat:read $x)) ($b (nat:read $y)))
            (if (or (== $a Unresolved) (== $b Unresolved)) (Unresolved stream label)
              (let $onset (+ 1 (+ $base (if (< $a $b) $a $b)))
                 (if (and (not (== $a $b)) (< $onset $stop))
                    (stream:carry $u $v (+ 3 $base) $onset (DifferentAt $onset) $old $other $span $remaining)
                    (stream:carry $u $v (+ 3 $base) $stop $best $old $other $span $remaining))))))
        ($failure (Unresolved stream step))))))

; Keep one pair of states. A return repeats every future comparison
; at a strictly greater depth; repeated heads alone do not suffice.
(= (stream:carry $s $t $base $stop $best $old $other $span $remaining)
   (if (and (== $s $old) (== $t $other)) $best
     (if (== $remaining 1)
        (let $next (* 2 $span) (stream:scan $s $t $base $stop $best $s $t $next $next))
        (stream:scan $s $t $base $stop $best $old $other $span (- $remaining 1)))))
