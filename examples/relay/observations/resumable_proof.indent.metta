import!(&self, checker)
import!(&self, article)
import!(&self, guest)
import!(&self, theory)
import!(&self, system)

# The permission concerns the live function, including the chosen argument.
choose-end :: Nat -> Nat -> Nat
def choose-end($x, $y):
    $x

bind!(&term, @fn{x, Nat, fn{y, Nat, Refl{x}}})
bind!(&goal, @Pi{x, Nat, Pi{y, Nat, Id{Nat, choose-end{x, y}, x}}})
def current():
    let* $p = &term, $t = &goal in car-atom(type:check($p, $t))
current()

# Send a proof alone. With the argument probes, pause at the first match.
bind!(&proof, let* $q = article:question(&self, &term, 3),
    Certified{DependentProofs, has{$p, $t, $a}} = article:certify(Dependent, $q, 60000) in $p)
bind!(&receiver, checker:open(DependentProofs))
bind!(&fine, system:args() == @[probes])
def start($request):
    let Ready{$submit} = &receiver in
        if &fine:
            [$submit, @Search{$request, Probes}]
        else:
            [$submit, @Search{$request}]
def first-match($reader):
    let $page = guest:visit($reader, 1) in
        if &fine and $page == @Page{[], paused}:
            let ProbeFrontier{$n, $steps, $spent, $left, $states, $met, $fired, $status} = work:view($reader) in
                if $met == 0:
                    first-match($reader)
                else:
                    $page
        else:
            $page
bind!(&work, let $p = &proof in start(@Infer{has{$p}, 250000}))
guest:visit(&work, 0)
first-match(&work)
work:view(&work)
bind!(&history, work:fork(&work))

# Keep a separate historical reader before narrowing the delegated one.
bind!(&desk, world:recorded(@[Waiting{}]))
bind!(&grant, world:grant(&desk, Requires(Has(&term, &goal), @Rule{take{Waiting{}}, Sent{}})))
bind!(&proposal, propose(&grant))
work:watch(&work, &grant, &proposal)
work:fork(&work)
bind!(&recipient, work:transfer(&work))
work:view(&work)
add-atom(&self, @`=`{unrelated{$x}, $x})
guest:visit(&recipient, 1)
work:view(&recipient)

# Change the result without changing either argument type.
remove-atom(&self, @`=`{choose-end{$x, $y}, $x})
add-atom(&self, @`=`{choose-end{$x, $y}, $y})
current()
guest:visit(&recipient, 250000)
commit(&grant, &proposal)
world:facts(&desk)
work:cancel(&recipient)

# Recover the original statement. Swapping the two binders must fail.
let* Report{[answer{$t, $a}], Unproved{$n}, Withheld{0}, Waiting{0}} = guest:visit(&history, 250000),
     $old = theory:read-result($t),
     $type = theory:read-result($a),
     $p = &proof,
     Ready{$submit} = &receiver,
     $other = @fn{x, Nat, fn{y, Nat, Refl{y}}} in
    Recovered(Has($old, $type),
              [$submit, @For{has{$p, $old, $type}, 250000}],
              [$submit, @For{has{$p, $other, $type}, 250000}])
work:view(&history)
work:cancel(&history)
