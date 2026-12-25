; Infinite program models. The carrier has points a+d*k (k a natural).
; A proposed step sends index k to 1+m*k. With d,m positive, it misses
; the root and is injective. The actual orbit need not exhaust the carrier.
!(import! &self relation)
!(import-as! &self conversion conv)
!(import! &self relay (reverse))
!(import! &self set)

; Symbolic evaluation of one scoped, pure integer expression.
; (Line c s) means c + k*s for every k >= 0. No user operation is invoked.
(= (orbit:integer $x)
   (if (== (get-metatype $x) Grounded)
      (let $bits (integer:bit-length $x) (== (get-metatype $bits) Grounded)) False))

(= (orbit:op $op $left $right)
   (case ($left $right)
     ((((Line $a $b) (Line $c $d))
       (case $op
         ((+ (Line (+ $a $c) (+ $b $d)))
          (- (Line (- $a $c) (- $b $d)))
          (* (if (or (== $b 0) (== $d 0))
                (Line (* $a $c) (+ (* $a $d) (* $b $c))) Unknown))
          ($other Unknown))))
      ($bad Unknown))))

(= (orbit:less $a $b)
   (if (< $a 0) (if (<= $b 0) Yes Varies)
                 (if (>= $b 0) No Varies)))
(= (orbit:zero $a $b)
   (if (== $b 0) (if (== $a 0) Yes No)
     (if (or (> (* $a $b) 0) (not (== (% $a $b) 0))) No Varies)))

(= (orbit:compare $op $left $right)
   (case (orbit:op - $left $right)
     (((Line $a $b)
       (case $op
         ((< (orbit:less $a $b))
          (<= (orbit:less (- $a 1) $b))
          (> (orbit:less (- 0 $a) (- 0 $b)))
          (>= (orbit:less (- -1 $a) (- 0 $b)))
          (== (orbit:zero $a $b))
          ($other Unknown))))
      ($bad Unknown))))

(= (orbit:condition $env $test)
   (case (scope:view $test)
     (((Children ($op $x $y))
       (case (scope:view $op)
         (((Leaf $rel) (orbit:compare $rel (orbit:eval $env $x) (orbit:eval $env $y)))
          ($bad Unknown))))
      ($other Unknown))))

(= (orbit:eval $env $e)
   (case (scope:view $e)
     (((Bound 0) $env)
      ((Leaf $x) (if (orbit:integer $x) (Line $x 0) Unknown))
      ((Children ($op $x $y))
       (case (scope:view $op)
         (((Leaf $f) (orbit:op $f (orbit:eval $env $x) (orbit:eval $env $y)))
          ($bad Unknown))))
      ((Children ($op $test $yes $no))
       (if (== (scope:view $op) (Leaf if))
          (case (orbit:condition $env $test)
            ((Yes (orbit:eval $env $yes))
             (No (orbit:eval $env $no))
             ($other Unknown))) Unknown))
      ($other Unknown))))

; Trace entries precede the anchor. A budget limits attempts, not the
; number of points covered by a positive result.
(= (orbit:seek $body $state $back $fuel)
   (if (== $fuel 0) (Pending $state)
     (case (orbit:eval (Line $state 0) $body)
       (((Line $y 0)
          (if (set:nat $y)
              (if (> $y $state)
                 (orbit:try $body $state $y (- $y $state) $back $fuel)
                 (if (== $y $state) (Stationary $state)
                     (orbit:seek $body $y (cons-atom $state $back) (- $fuel 1))))
              (Outside natural)))
        ($other (Outside expression))))))

(= (orbit:try $body $a $y $d $back $fuel)
   (case (orbit:eval (Line $a $d) $body)
     (((Line $value $slope)
       (if (and (== $value $y) (and (> $slope 0) (== (% $slope $d) 0)))
           (Orbit (reverse $back) $a $d (// $slope $d))
           (orbit:seek $body $y (cons-atom $a $back) (- $fuel 1))))
      ($other (orbit:seek $body $y (cons-atom $a $back) (- $fuel 1))))))

(= (orbit:find $fn $start $fuel)
   (if (and (set:closed $fn) (and (set:nat $start) (set:nat $fuel)))
     (case $fn
       (((fn x (ctx $body x)) (orbit:seek $body $start () $fuel))
        ($other (Outside function))))
     InvalidInput))

; A prefix is checked at its supplied states, not by running the finder.
(= (orbit:visit $body $state $reported)
   (if (and (set:nat $state) (== $state $reported))
       (case (orbit:eval (Line $state 0) $body)
         (((Line $y 0) $y) ($other Unknown)))
       Invalid))

(= (orbit:shape $path $a $d $m)
   (if (and (== (get-metatype $path) Expression)
            (and (set:nat $a) (and (set:nat $d) (set:nat $m))))
       (and (and (> $d 0) (> $m 0))
            (foldl-atom $path True $ok $s (and $ok (set:nat $s)))) False))

(= (orbit:check $fn $seed $w)
   (if (and (set:closed $fn) (set:closed $w))
       (orbit:verify $fn $seed $w) InvalidInput))
(= (orbit:verify $fn $seed $w)
   (case (Question $fn $w)
     (((Question (fn x (ctx $body x)) (Orbit $path $a $d $m))
       (if (and (set:nat $seed) (orbit:shape $path $a $d $m))
          (if (== (foldl-atom $path $seed $state $p (orbit:visit $body $state $p)) $a)
             (case (orbit:eval (Line $a $d) $body)
               (((Line $y $stride)
                 (if (and (== $y (+ $a $d)) (== $stride (* $d $m)))
                     (Infinite $w) Rejected))
                ($other Unresolved)))
             Rejected)
          InvalidInput))
      ($bad InvalidInput))))

; The live question needs a current method as well as a symbolic model.
(= (orbit:review $method $seed $w)
   (case (method:valid $method)
     ((True (orbit:check (method:source $method) $seed $w))
      (False NotCurrent)
      ($other Unavailable))))

; This fragment has no named callees. Take the entry from the caller
; and the code from the method. Check the full question in one request.
(= (orbit:article $fn $method $seed $w)
   (let $p (method:plan $method)
      (quote (InfiniteProgram (IntegerRegion (ScopedRecords) $fn $p) $seed $w))))
(= (orbit:audit $service $authority $article)
   (case (conv:audit $service $authority (cons-atom $article ()))
     (((Audited $reader ((Receipt $id $verdict))) $verdict)
      ($other $other))))

; Carrier membership isn't reachability. Invert k -> 1+m*k until
; reaching zero or encountering a missing predecessor. m=1 is exact
; without any iteration. Budget exhaustion is not a negative result.
(= (orbit:predecessor $k $m $left)
   (if (or (== $k 0) (== $m 1)) True
     (if (== $left 0) (Pending $k)
        (let $before (- $k 1)
          (if (== (% $before $m) 0)
             (orbit:predecessor (// $before $m) $m (- $left 1)) False)))))

(= (orbit:contains $w $query $x $fuel)
   (case $w
     (((Orbit $path $a $d $m)
       (if (and (orbit:shape $path $a $d $m) (and (set:nat $x) (set:nat $fuel)))
         (let $on-ray (and (>= $x $a) (== (% (- $x $a) $d) 0))
            (case $query
              ((Carrier $on-ray)
               (Visited
                 (if (foldl-atom $path False $seen $v (or $seen (== $v $x))) True
                    (if $on-ray (orbit:predecessor (// (- $x $a) $d) $m $fuel) False)))
               ($other UnknownQuestion))))
         InvalidInput))
      ($other InvalidInput))))

; A finite material observation of the infinite *orbit*, including its
; prefix. Limit the graph separately from the requested number of steps.
(= (orbit:sample $method $seed $w $count $budget)
   (if (and (set:nat $count) (set:nat $budget))
     (case (orbit:review $method $seed $w)
       (((Infinite (Orbit $path $a $d $m))
         (let* (($size (size-atom $path))
                ((Sample $end $back)
                  (foldl-atom (range-atom 0 $count) (Sample 0 ()) (Sample $k $xs) $t
                    (if (< $t $size)
                        (Sample $k (cons-atom ($t (index-atom $path $t)) $xs))
                        (Sample (+ 1 (* $m $k)) (cons-atom ($t (+ $a (* $d $k))) $xs))))))
           (relation:slice (reverse $back) $budget)))
        ($other $other)))
     InvalidInput))
