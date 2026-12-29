# Run with --syntax indent --relay-text source langdef/definitions/Relay.module.
import!(&self, guest)
import!(&self, theory)
import-as!(&self, numerals, nat)

atom temperature{north, 8}
atom temperature{south, 5}
atom temperature{east, 8}

def warmer($n):
    1 + $n

# Read the definition once. Compile its rules and the query separately.
bind!(&rules, guest:compile-checked(document:text(&source), "Ordinary"))
bind!(&query, @(transform &self:
    temperature{$place, $value}
yield warmer{$value}))
bind!(&request, guest:project(Space(&self, [warmer]), &query, 22))

def deliver(Compiled{$n, $frames, $image}, Projection{$fn, $job}, $budget):
    case guest:readings($image, $job, $budget):
        Report{[Delivered{$xs}], $unproved, Withheld{0}, Waiting{0}} =>
            let $ys = map-atom($xs, seen($site, ["Answer", $v, ["Start"]]),
                nat:read(theory:read-result($v))) in
                Readings(sort-atom($ys))
        $other => $other

deliver(&rules, &request, 0)
deliver(&rules, &request, 600000)
