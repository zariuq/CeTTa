; Two bridge lanes and the ferry reach town for 12. The road from
; east reaches cove, where the tariff has yet to be set.
(route harbour bridge 4)
(route harbour bridge 4)
(route harbour ferry 5)
(route east dock 2)
(relay bridge town 6)
(relay ferry town 5)
(relay dock cove 3)
(tariff town 2)

(= (trip-cost $c1 $c2 $fee) (+ (+ $c1 $c2) $fee))

(= (three-leg-match $origin)
   (match &self (, (route $origin $hub $c1)
                   (relay $hub $dest $c2)
                   (tariff $dest $fee))
     (Trip $hub $dest (trip-cost $c1 $c2 $fee))))

(= (three-leg-transform $origin)
   (transform &self (, (route $origin $hub $c1)
                       (relay $hub $dest $c2)
                       (tariff $dest $fee))
     (Trip $hub $dest (trip-cost $c1 $c2 $fee))))

(= (staged-join $origin)
   (let ($hub $c1) (match &self (route $origin $hub $c1) ($hub $c1))
     (match &self (, (relay $hub $dest $c2) (tariff $dest $fee))
       (Trip $hub $dest (trip-cost $c1 $c2 $fee)))))

(= (trip-count $origin)
   (count (reify (three-leg-match $origin))))

; 1. Direct three-leg native match and transform preserve duplicate paths
;    and empty-leg zeros identically.
!(MatchThreeLeg (three-leg-match harbour))
!(TransformThreeLeg (three-leg-transform harbour))
!(EmptyCounts (trip-count pier) (trip-count east))

; 2. Separate case with genuine stored named binders in an isolated space.
;    Two duplicate north readings join with two alpha-equivalent calibration
;    binders (4 occurrences), plus one south multiplier binder.
!(let* (($cal (new-space))
        ($_1 (add-atom $cal (sensor north 10)))
        ($_2 (add-atom $cal (sensor north 10)))
        ($_3 (add-atom $cal (sensor south 7)))
        ($_4 (add-atom $cal (adjust north (fn raw (+ raw 5)))))
        ($_5 (add-atom $cal (adjust north (fn v (+ v 5)))))
        ($_6 (add-atom $cal (adjust south (fn raw (* raw 2)))))
        ($mp (take (search (match $cal (, (sensor $site $v) (adjust $site $f))
                     (Calibrated $site $f ($f $v)))) 10))
        ($tp (take (search (transform $cal (, (sensor $site $v) (adjust $site $f))
                     (Calibrated $site $f ($f $v)))) 10))
        ($job (search (amb
                (count (reify (match $cal (, (sensor north $v) (adjust north $f)) ($f $v))))
                (count (reify (match $cal (, (sensor south $v) (adjust south $f)) ($f $v)))))))
        ($_s (work:schedule $job dfs))
        ($p1 (take $job 1))
        ($_w (add-atom $cal (weather north clear)))
        ($_o (add-atom $cal (sensor west 99)))
        ($reval-irrel (work:revalidate $job))
        ($_b (add-atom $cal (adjust north (fn r (+ r 1)))))
        ($reval-rel (work:revalidate $job))
        ($after (take $job 1)))
   (StoredBinders
     $mp (== $mp $tp)
     $p1 $reval-irrel $reval-rel $after))

; 3. Retained search revalidation on irrelevant edits and invalidation on
;    relevant edits, including both an empty first leg (pier) and an empty
;    third leg (east -> dock -> cove with no tariff for cove).
!(let* (($empty1 (search (amb (trip-count pier) (trip-count harbour))))
        ($_s1 (work:schedule $empty1 dfs))
        ($p1 (take $empty1 1))
        ($_i1 (add-atom &self (weather pier fog)))
        ($_i2 (add-atom &self (route cove bridge 3)))
        ($r1 (work:revalidate $empty1))
        ($rest1 (take $empty1 2))
        ($empty3 (search (amb (trip-count east) (trip-count harbour))))
        ($_s3 (work:schedule $empty3 dfs))
        ($p3 (take $empty3 1))
        ($_i3 (add-atom &self (tariff island 7)))
        ($r3-irrel (work:revalidate $empty3))
        ($_rel3 (add-atom &self (tariff cove 4)))
        ($r3-rel (work:revalidate $empty3))
        ($after3 (take $empty3 2))
        ($empty1b (search (amb (trip-count pier) (trip-count harbour))))
        ($_s1b (work:schedule $empty1b dfs))
        ($p1b (take $empty1b 1))
        ($_rel1 (add-atom &self (route pier bridge 1)))
        ($r1-rel (work:revalidate $empty1b))
        ($after1b (take $empty1b 2)))
   (RetainedEmptyLegs
     (EmptyFirst $p1 $r1 $rest1)
     (EmptyLast $p3 $r3-irrel $r3-rel $after3)
     (EmptyFirstInvalidated $p1b $r1-rel $after1b)))

; One match takes its tariff at entry. With two separate matches the
; bridge can consult the tariff after the ferry has already arrived.
!(let* (($orig-all (take (search (staged-join harbour)) 10))
        ($single (work:live (three-leg-match harbour)))
        ($_once (work:schedule $single dfs))
        ($single-first (take $single 1))
        ($snap (search (staged-join harbour)))
        ($_ss (work:schedule $snap dfs))
        ($live (work:live (staged-join harbour)))
        ($_sl (work:schedule $live dfs))
        ($s1 (take $snap 1))
        ($l1 (take $live 1))
        ($choices (work:choices $live))
        ($ticket (let (InFlight $id $val) (car-atom $choices) $id))
        ($sel (work:select $live $ticket))
        ($_edit (add-atom &self (tariff town 9)))
        ($single-rest (take $single 10))
        ($snap-reval (work:revalidate $snap))
        ($snap-rest (take $snap 10))
        ($live-rest (take $live 10))
        ($fresh (take (search (staged-join harbour)) 10)))
   (LiveVsSnapshotVsFresh
     $orig-all
     (OneMatch $single-first $single-rest)
     $s1 $l1 (size-atom $choices) $sel
     $snap-reval $snap-rest
     $live-rest
     $fresh))

; 5. Controls on permission/revocation, side effects, and cancellation.
!(let* (($hall (world:recorded (quote ((Active)))))
        ($pass (world:grant $hall (quote (Rule (read (Active)) (,)))))
        ($proposal (propose $pass))
        ($prev (preview $proposal))
        ($guarded (work:live (amb
                    (match &self (, (route harbour ferry $c1)
                                    (relay ferry $d $c2)
                                    (tariff $d 2))
                      (Permitted $d (trip-cost $c1 $c2 2)))
                    (let* (($k (+ 1 2))
                           ($_rev (world:revoke $hall $pass))
                           ($_bad (add-atom &self (dispatched $k))))
                      (AfterRevoke $k)))))
        ($_sg (work:schedule $guarded dfs))
        ($w (work:watch $guarded $pass $proposal))
        ($g1 (take $guarded 3 (Dispatches 100)))
        ($g2 (take $guarded 2))
        ($gv (work:view $guarded))
        ($side-effects (count (reify (match &self (dispatched $x) $x))))
        ($gc (work:cancel $guarded))
        ($after-cancel (take $guarded 1))
        ($mid (work:live (staged-join harbour)))
        ($_sm (work:schedule $mid dfs))
        ($m1 (take $mid 1))
        ($mc (work:cancel $mid))
        ($m2 (take $mid 5)))
   (Controls
     $prev $w $g1 $g2 $gv $side-effects $gc $after-cancel
     $m1 $mc $m2))
