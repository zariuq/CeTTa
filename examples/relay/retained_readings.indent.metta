# Keep the two north readings already selected. The south query is
# still ahead of us, so it can include the afternoon update.
atom reading{north, warm}
atom reading{north, warm}
atom reading{south, cold}
bind!(&job, search(amb(
    [seen(north, $x) for reading{north, $x} in &self],
    [seen(south, $x) for reading{south, $x} in &self])))
work:schedule(&job, dfs)
take(&job, 1)
bind!(&frontier, work:view(&job))
bind!(&ticket, let InFlight{$id, $next} = car-atom(work:choices(&job)) in $id)
add-atom(&self, reading{south, wet})
take(&job, 1)
work:revalidate(&job)
&frontier == work:view(&job)
work:select(&job, &ticket)
take(&job, 6)

# No west readings was an answer too. It is now out of date.
bind!(&later, search(amb(count(reify([$x for reading{west, $x} in &self])), next)))
work:schedule(&later, dfs)
take(&later, 1)
add-atom(&self, reading{west, dry})
work:revalidate(&later)
take(&later, 1)
work:cancel(&later)

# We can still follow a new road from a town we have yet to visit.
import!(&self, relay)
atom road{here, mill}
atom road{here, lake}
atom road{mill, town}
def reach($x):
    amb($x, let $y = [$y for road{$x, $y} in &self] in reach($y))

bind!(&walk, search(reach(here)))
work:schedule(&walk, dfs)
take(&walk, 3)
add-atom(&self, saw{rain{at{noon}}, lake})
add-atom(&self, road{town, sea})
work:revalidate(&walk)
take(&walk, 9)
