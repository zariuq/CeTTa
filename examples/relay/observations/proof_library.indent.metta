# Read the helper names once and ask for the expanded claim.
include("proof_inputs.metta")
import!(&self, article)
import!(&self, theory)

bind!(&claim, article:question(&self, @Ref(circle), 3))
article:question(&self, @Ref(circle), 2)

let* Elaborated{$T, $body} = type:elaborate(Ref(circle)),
     has{$opened, $A} = &claim in
    Expansion($T == $A, $body == $opened,
              car-atom(type:equal($T, $body, $opened)),
              theory:check(ExplicitPaths, @has($body, $T), 100000),
              theory:check(Dependent, &claim, 100000))

bind!(&cert, article:certify(ExplicitPaths, &claim, 100000))
let* Certified{$checker, has{$proof, $term, $type}} = &cert,
     Inferred{$name, has{$p, $x, $a}} = theory:infer($checker, @has($proof), 100000) in
    Recovered($checker, $x == $term, $a == $type)

# A different proof can have the same type.
let* Certified{$checker, has{$proof, $term, $type}} = &cert,
     $other = @fn(A, fn(x, fn(y, fn(p, Refl(x))))) in
    Alternative(car-atom(type:check($other, $type)),
                car-atom(type:equal($type, $other, $term)),
                theory:check($checker, @has($proof, $other, $type), 100000))
