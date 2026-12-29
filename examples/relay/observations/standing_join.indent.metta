# Compile Relay.module at Ordinary or ArgumentFirst and grant it as &image.
import!(&self, guest)
import!(&self, theory)
import-as!(&self, numerals, nat)

bind!(&station, new-space())
add-atom(&station, sample{north, Pair{2, True}})
add-atom(&station, sample{north, Pair{2, True}})
add-atom(&station, enabled{north, True})
add-atom(&station, enabled{south, False})

def live():
    [if $on: $record else: { Pair(0, False) }
     for (sample{$site, $record}, enabled{$site, $on}) in &station]

def prepare():
    guest:project(Space(&station, []), @(transform &self:
        sample{$site, $record}
        enabled{$site, $on}
    yield if $on: $record else: { Pair{0, False} }), 24)

# No job has run yet. The new southern sample has a partner.
bind!(&before, answers:values(reify(live())))
bind!(&saved, prepare())
add-atom(&station, sample{south, Pair{1, True}})
bind!(&after, answers:values(reify(live())))
bind!(&fresh, prepare())
Selection(&before, &after)

def decode(seen{$key, ["Answer", $value, ["Start"]]}):
    let Pair{$n, $flag} = theory:read-result($value) in Pair(nat:read($n), $flag)

def compare($when, Projection{$worker, $job}):
    case guest:readings(document:text(&image), $job, 600000):
        Report{[Delivered{$xs}], $unproved, Withheld{0}, Waiting{0}} =>
            let $results = sort-atom(map-atom($xs, $item, decode($item))) in
                Compared($when, size-atom($results),
                    AtEntry(sort-atom(&before) == $results),
                    AfterEdit(sort-atom(&after) == $results))
        $other => Unconfirmed($when, $other)

compare(saved, &saved)
compare(fresh, &fresh)
