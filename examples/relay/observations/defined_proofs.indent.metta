# Run with --syntax indent --relay-text source langdef/relay/Dependent.module.
import!(&self, guest)
import!(&self, article)
import!(&self, syntax)
import!(&self, theory)

# Only the proof travels. The receiver reconstructs both the term and its type.
def send($program):
    let* Elaborated{$a, $t} = type:elaborate($program),
        Certified{DependentProofs, has{$proof, $term, $type}} =
            article:certify(Dependent, @has{$t, $a}, 60000) in $proof

bind!(&proof, send(@fn{x, Nat, fn{y, Nat, Refl{x}}}))
bind!(&ports, syntax:goals(DependentProofs))
bind!(&checker, guest:firings(document:text(&source), "Core", Proofs))

def ask(Compiled{$n, $frames, $image}, Ready{$prepare}, $request, $budget):
    case guest:replies($image, [$prepare, $request], $budget):
        Report{$rows, Unproved{$nmiss}, Withheld{0}, Waiting{0}} => $rows
        $other => $other

def recover($proof, $budget):
    case ask(&checker, &ports, @Infer{has{$proof}, 60000}, $budget):
        [answer{$t, $a}] => Has(theory:read-result($t), theory:read-result($a))
        $other => $other

def check($proof, Has{$t, $a}):
    let $reply = ask(&checker, &ports, @For{has{$proof, $t, $a}, 60000}, 250000) in
        Program(car-atom(type:check($t, $a)), Proof($reply))

recover(&proof, 1)
bind!(&statement, recover(&proof, 250000))
let $statement = &statement in $statement
check(&proof, &statement)

# Both functions are well typed. The second refers to the other binder.
let Elaborated{$a, $t} = type:elaborate(fn(x, Nat, fn(y, Nat, Refl(y)))) in
    check(&proof, Has($t, $a))
