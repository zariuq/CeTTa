include("live_stations.metta")

# Check before resuming the proof and before publishing the prediction.
def finish-at($east, $west, $world, $study, $proposal):
    case [status($east), status($west)]:
        [current, current] =>
            let Proposal{$_m, $_claim, $job, $g, $ticket} = $proposal in
                case guest:visit($job, 2000000):
                    Report{[accepted{}], Unproved{$n}, Withheld{0}, Waiting{0}} =>
                        deliver($east, $west, $world, $study, $g, $ticket)
                    $other => $other
        $changed => Withheld($changed)

def deliver($east, $west, $world, $study, $g, $ticket):
    case [status($east), status($west), request($study, At(samples($world)))]:
        [current, current, Selected{$winner}] =>
            let $installed = filter-atom(world:facts($world), $row, car-atom($row) == Using) in
                if $installed == @[Using($winner)]:
                    commit($g, $ticket)
                else:
                    Withheld(changed-program)
        $why => Withheld($why)

bind!(&base, learn:study(&before, &trials, matches-map, By(instrument)))
request(&base, Comparisons)
bind!(&chosen, let Selected{$m} = request(&base, At([seed, west])) in $m)
bind!(&hall, let $m = &chosen in world:recorded(@[Samples([seed, west]), Slot(3), Using($m)]))
bind!(&old, prepare-east(&hall, &base, 3))
summary(&old)

# Change only the helper installed in the east.
edit-helper(&hall, &chosen, &east, twice, step)
edit-helper(&hall, &chosen, &west, twice, step)
finish-at(&left, &right, &hall, &base, &old)
bind!(&next, let Read{$c} = refresh(&left) in $c)
bind!(&still, let Kept{$c} = refresh(&right) in $c)
bind!(&after, let Resolved{$xs} = resolve-pair(&next, &still, &ambiguous) in $xs)
bind!(&revised, update-one(&base, &before, &after))
request(&revised, Comparisons)
chosen(request(&revised, Why([seed, west])))

# Compare with a fresh study, including withdrawals.
bind!(&a, listen-to(&east, &names))
bind!(&b, listen-to(&west, &names))
bind!(&fresh, let Resolved{$xs} = resolve-pair(&a, &b, &ambiguous) in
    learn:study($xs, &trials, matches-map, By(instrument)))
request(&fresh, Comparisons)
map-atom(@[[], [seed], [west], [seed, west]], $ids, request(&fresh, Why($ids)) ==
    request(&revised, Why($ids)))
bind!(&winner, let Selected{$m} = request(&revised, At([seed, west])) in $m)
switch-phase(&hall, Editing(), Using(&winner))
let Proposal{$_m, $_claim, $job, $_g, $_ticket} = &old in
    Earlier(publish(&old), work:cancel($job))
bind!(&new, prepare-east(&hall, &revised, 3))
summary(&new)
finish-at(&next, &still, &hall, &revised, &new)
let Proposal{$_m, $_claim, $job, $_g, $_ticket} = &new in work:cancel($job)
filter-atom(world:facts(&hall), $row, not(car-atom($row) == Using))
map-atom([&next, &still, &a, &b], $col, release($col))
map-atom([&fresh, &revised, &base], $study, request($study, Close))
