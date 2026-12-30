# A proof authorizes a particular action on a particular definition.
import!(&self, develop, [auto])

scale :: Nat -> Nat
def scale($n):
    $n + $n

twice :: Nat -> Nat
def twice($n):
    scale($n)

bind!(&goal, @Pi{n, Nat, Id{Nat, twice{n}, n + n}})
bind!(&find, auto(&goal, []))
take(&find, 1, 1)
bind!(&answer, take(&find, 2, 200000))
bind!(&proof, let Page{[Proved{Definition{$T, $p}}], complete} = &answer in $p)
let* $p = &proof, $T = &goal in car-atom(type:check($p, $T))

bind!(&hall, world:recorded(@[Request{21}]))
bind!(&rule, let $v = twice(21) in @Rule{take{Request{21}}, Reply{21, $v}})
bind!(&right, Requires(Has(&proof, &goal), &rule))
bind!(&permit, world:grant(&hall, &right))
bind!(&offer, propose(&permit))
preview(&offer)
twice(21)

# Copy the two ordinary clauses into a module and watch its search
# with the same authority as the proposed reply.
def equation($f):
    match(&self, `=`{[$f, $x], $body}, @Record{`=`{[$f, $x], $body}})

bind!(&look, module:install(Source(equation(twice), equation(scale))))
bind!(&job, module:search(&look, @amb{twice{21}, twice{42}}))
work:watch(&job, &permit, &offer)
take(&job, 1, 1)

# A new definition elsewhere leaves the same permission in force.
def unrelated($x):
    $x
preview(propose(&permit))
take(&job, 1)

# Change only the helper, after selection and before commitment.
remove-atom(&self, @`=`(scale($n), $n + $n))
add-atom(&self, @`=`(scale($n), $n + 1))
twice(21)
let* $p = &proof, $T = &goal in car-atom(type:check($p, $T))
take(&job, 2)
commit(&permit, &offer)
world:facts(&hall)
work:cancel(&job)

# A restored formula needs a fresh grant and a new proposal.
remove-atom(&self, @`=`(scale($n), $n + 1))
add-atom(&self, @`=`(scale($n), $n + $n))
let* $p = &proof, $T = &goal in car-atom(type:check($p, $T))
commit(&permit, &offer)
bind!(&new, world:grant(&hall, &right))
commit(&new, &offer)
commit(&new, propose(&new))
world:facts(&hall)
