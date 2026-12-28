# Two bridge lanes and a ferry reach town for 12. The road from east
# reaches cove, where the tariff has yet to be set.
atom route{harbour, bridge, 4}
atom route{harbour, bridge, 4}
atom route{harbour, ferry, 5}
atom route{east, dock, 2}
atom relay{bridge, town, 6}
atom relay{ferry, town, 5}
atom relay{dock, cove, 3}
atom tariff{town, 2}

def trip-cost($c1, $c2, $fee):
    $c1 + $c2 + $fee

def three-leg-match($origin):
    [Trip($hub, $dest, trip-cost($c1, $c2, $fee))
        for (route{$origin, $hub, $c1},
             relay{$hub, $dest, $c2},
             tariff{$dest, $fee}) in &self]

def three-leg-transform($origin):
    transform &self:
        route{$origin, $hub, $c1}
        relay{$hub, $dest, $c2}
        tariff{$dest, $fee}
    yield Trip($hub, $dest, trip-cost($c1, $c2, $fee))

def staged-join($origin):
    let [$hub, $c1] = [[$hub, $c1] for route{$origin, $hub, $c1} in &self] in
        [Trip($hub, $dest, trip-cost($c1, $c2, $fee))
            for (relay{$hub, $dest, $c2}, tariff{$dest, $fee}) in &self]

def trip-count($origin):
    count(reify(three-leg-match($origin)))

MatchThreeLeg(three-leg-match(harbour))
TransformThreeLeg(three-leg-transform(harbour))
EmptyCounts(trip-count(pier), trip-count(east))

# The two adjustments use different binder names. Each applies to each
# north reading, so the four calibrated readings keep their multiplicity.
let* $cal = new-space(),
     $_1 = add-atom($cal, sensor{north, 10}),
     $_2 = add-atom($cal, sensor{north, 10}),
     $_3 = add-atom($cal, sensor{south, 7}),
     $_4 = add-atom($cal, adjust{north, fn(raw, raw + 5)}),
     $_5 = add-atom($cal, adjust{north, fn(v, v + 5)}),
     $_6 = add-atom($cal, adjust{south, fn(raw, raw * 2)}),
     $mp = take(search([Calibrated($site, $f, $f($v))
        for (sensor{$site, $v}, adjust{$site, $f}) in $cal]), 10),
     $tp = take(search(transform $cal:
         sensor{$site, $v}
         adjust{$site, $f}
     yield Calibrated($site, $f, $f($v))), 10),
     $job = search(amb(
         count(reify([$f($v) for (sensor{north, $v}, adjust{north, $f}) in $cal])),
         count(reify([$f($v) for (sensor{south, $v}, adjust{south, $f}) in $cal])))),
     $_s = work:schedule($job, dfs),
     $p1 = take($job, 1),
     $_w = add-atom($cal, weather{north, clear}),
     $_o = add-atom($cal, sensor{west, 99}),
     $reval-irrel = work:revalidate($job),
     $_b = add-atom($cal, adjust{north, fn(r, r + 1)}),
     $reval-rel = work:revalidate($job),
     $after = take($job, 1) in
    StoredBinders($mp, $mp == $tp, $p1, $reval-irrel, $reval-rel, $after)

# Even an empty lookup depends on the key that was tried.
let* $empty1 = search(amb(trip-count(pier), trip-count(harbour))),
     $_s1 = work:schedule($empty1, dfs),
     $p1 = take($empty1, 1),
     $_i1 = add-atom(&self, weather{pier, fog}),
     $_i2 = add-atom(&self, route{cove, bridge, 3}),
     $r1 = work:revalidate($empty1),
     $rest1 = take($empty1, 2),
     $empty3 = search(amb(trip-count(east), trip-count(harbour))),
     $_s3 = work:schedule($empty3, dfs),
     $p3 = take($empty3, 1),
     $_i3 = add-atom(&self, tariff{island, 7}),
     $r3-irrel = work:revalidate($empty3),
     $_rel3 = add-atom(&self, tariff{cove, 4}),
     $r3-rel = work:revalidate($empty3),
     $after3 = take($empty3, 2),
     $empty1b = search(amb(trip-count(pier), trip-count(harbour))),
     $_s1b = work:schedule($empty1b, dfs),
     $p1b = take($empty1b, 1),
     $_rel1 = add-atom(&self, route{pier, bridge, 1}),
     $r1-rel = work:revalidate($empty1b),
     $after1b = take($empty1b, 2) in
    RetainedEmptyLegs(
        EmptyFirst($p1, $r1, $rest1),
        EmptyLast($p3, $r3-irrel, $r3-rel, $after3),
        EmptyFirstInvalidated($p1b, $r1-rel, $after1b))

# Publish a second tariff after the ferry arrives. A single match
# retains its entry view. The staged match can read the new tariff.
let* $orig-all = take(search(staged-join(harbour)), 10),
     $single = work:live(three-leg-match(harbour)),
     $_once = work:schedule($single, dfs),
     $single-first = take($single, 1),
     $snap = search(staged-join(harbour)),
     $_ss = work:schedule($snap, dfs),
     $live = work:live(staged-join(harbour)),
     $_sl = work:schedule($live, dfs),
     $s1 = take($snap, 1),
     $l1 = take($live, 1),
     $choices = work:choices($live),
     $ticket = let InFlight{$id, $val} = car-atom($choices) in $id,
     $sel = work:select($live, $ticket),
     $_edit = add-atom(&self, tariff{town, 9}),
     $single-rest = take($single, 10),
     $snap-reval = work:revalidate($snap),
     $snap-rest = take($snap, 10),
     $live-rest = take($live, 10),
     $fresh = take(search(staged-join(harbour)), 10) in
    LiveVsSnapshotVsFresh(
        $orig-all, OneMatch($single-first, $single-rest),
        $s1, $l1, size-atom($choices), $sel,
        $snap-reval, $snap-rest, $live-rest, $fresh)

# Withdraw permission before the dispatch is written.
let* $hall = world:recorded(@[Active{}]),
     $pass = world:grant($hall, @Rule{read{Active{}}, `,`{}}),
     $proposal = propose($pass),
     $prev = preview($proposal),
     $guarded = work:live(amb(
         [Permitted($d, trip-cost($c1, $c2, 2))
             for (route{harbour, ferry, $c1}, relay{ferry, $d, $c2}, tariff{$d, 2}) in &self],
         let* $k = 1 + 2,
              $_rev = world:revoke($hall, $pass),
              $_bad = add-atom(&self, dispatched{$k}) in
             AfterRevoke($k))),
     $_sg = work:schedule($guarded, dfs),
     $w = work:watch($guarded, $pass, $proposal),
     $g1 = take($guarded, 3, Dispatches(100)),
     $g2 = take($guarded, 2),
     $gv = work:view($guarded),
     $side-effects = count(reify([$x for dispatched{$x} in &self])),
     $gc = work:cancel($guarded),
     $after-cancel = take($guarded, 1),
     $mid = work:live(staged-join(harbour)),
     $_sm = work:schedule($mid, dfs),
     $m1 = take($mid, 1),
     $mc = work:cancel($mid),
     $m2 = take($mid, 5) in
    Controls($prev, $w, $g1, $g2, $gv, $side-effects,
             $gc, $after-cancel, $m1, $mc, $m2)
