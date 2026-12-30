# Two rectangles with a common height.
include("score_program.metta")
bind!(&book, plan:book(&self, []))
include("natural_operators.metta")

area :: Nat -> Nat -> Nat -> Nat
def area($a, $b, $h):
    $a * $h + $b * $h

bind!(&goal, @theorem(combine, [x, y, z, `:`, Nat],
    area(x, y, z) == (x + y) * z, using(times-over-plus)))
bind!(&problem, plan:interpret(&self, &goal))
bind!(&job, auto(&self, &book, &problem))
plan:exchange(&self, &measure, &goal, take(&job, 1, 1))
bind!(&answer, take(&job, 1, 3000000))
work:cancel(&job)
area(2, 2, 2)
area(1, 2, 3)

# Change the height while another search is paused.
bind!(&pending, auto(&self, &book, &problem))
take(&pending, 1, 1)
remove-atom(&self, `=`(area($a, $b, $h), $a * $h + $b * $h))
add-atom(&self, `=`(area($a, $b, $h), $a * $h + $b * $b))
area(2, 2, 2)
area(1, 2, 3)
plan:exchange(&self, &measure, &goal, take(&pending, 1, 3000000))
work:cancel(&pending)
plan:exchange(&self, &measure, &goal, &answer)

# The saved proof fits the restored definition.
remove-atom(&self, `=`(area($a, $b, $h), $a * $h + $b * $b))
add-atom(&self, `=`(area($a, $b, $h), $a * $h + $b * $h))
let Has{$p, $t} = plan:law(&self, &goal, &answer) in
    Proof(car-atom(type:check($p, $t)), $t)
bind!(&article, plan:exchange(&self, &measure, &goal, &answer))
let Article{$_, $doc} = &article in
    car-atom(reading:check($doc))
