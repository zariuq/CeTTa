include("paired_maps.metta")

# The two branches start alike. The eastern map predicts 7 at 3.
bind!(&first, learn:study(&programs, &trials, matches-map, By(instrument)))
request(&first, Comparisons)
chosen(request(&first, Why([seed, west])))
bind!(&original, let Selected{$m} = request(&first, At([seed, west])) in $m)
bind!(&world, let $m = &original in world:recorded(@[Samples([seed, west]), Slot(3), Using($m)]))
bind!(&old, prepare-east(&world, &first, 3))
summary(&old)

# The replacement agrees at 1. Its prediction at 3 is different.
bind!(&second, request(&first, replace-east(&typed-checked, &original)))
request(&second, Comparisons)
chosen(request(&second, Why([seed, west])))
bind!(&replacement, let Selected{$m} = request(&second, At([seed, west])) in $m)
replace-program(&world, &original, &replacement)
let Proposal{$_m, $_claim, $job, $_g, $_ticket} = &old in
    Earlier(publish(&old), work:cancel($job))
bind!(&new, prepare-east(&world, &second, 3))
summary(&new)
publish-east(&world, &second, &new)
let Proposal{$_m, $_claim, $job, $_g, $_ticket} = &new in work:cancel($job)
filter-atom(world:facts(&world), $row, not(car-atom($row) == Using))
request(&first, Close)
request(&second, At([seed, west]))
request(&second, Close)
