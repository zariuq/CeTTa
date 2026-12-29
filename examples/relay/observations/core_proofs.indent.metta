# The argument zero determines the omitted type Nat.
import!(&self, article)
import!(&self, theory)
id :: Definition(Pi(A, Sort(0), Pi(x, A, A)), fn(A, Sort(0), fn(x, A, x)))

def prove($application):
    let Elaborated($type, $term) = type:elaborate($application) in
        article:certify(Dependent, @has($term, $type), 60000)

# Infer both the term and its type from a proof alone.
bind!(&answer, prove(@Ref(id, zero)))
let* Certified($page, has($proof, $term, $type)) = &answer,
     Elaborated(Nat, $explicit) = type:elaborate(Ref(id, Nat, zero)),
     Inferred($name, has($p, $x, $a)) = theory:infer($page, @has($proof), 60000) in
    Reconstructed($term == $explicit, $term == $x, $a, type:normal($x))

# Both applications have type Nat. The proof of one cannot certify the other.
let* Certified($page, $claim) = &answer,
     has($proof, $term, $type) = $claim,
     Elaborated($b, $other) = type:elaborate(Ref(id, succ(zero))) in
    Results(theory:check($page, $claim, 60000),
            theory:check(Dependent, @has($other, $b), 60000),
            theory:check($page, @has($proof, $other, $b), 60000))

# A local hypothesis under two binders must still refer to the outer one.
let Certified($page, has($proof, $term, $type)) = prove(@fn(x, Nat, fn(y, Nat, Refl(x)))) in
    theory:check($page, @has($proof, fn(a, Nat, fn(b, Nat, Refl(a))), $type), 60000)

# An untyped binder needs a supplied domain. The policies stay separate.
short-id :: Definition(Pi(A, Sort(0), Pi(x, A, A)), fn(A, fn(x, x)))
let* Elaborated($a, $x) = type:elaborate(Ref(short-id, zero)),
     $q = @has($x, $a),
     Certified($page, $full) = article:certify(ExplicitPaths, $q, 60000) in
    Policies(theory:check(Dependent, $q, 60000),
             theory:check($page, $full, 60000),
             theory:check(DependentProofs, $full, 60000))

# Prepare a closed Transform goal and reject an undeclared constructor.
import!(&self, syntax)
let* Certified($page, has($proof, $term, $type)) = &answer,
     Ready($send) = syntax:goals($page),
     Goal($target, $query) = $send(@Infer(has($proof), 60000)),
     Goal($checked, $text) = $send(@For(has($proof, $term, $type), 60000)),
     $bad = @widens(proof:AtHomeInclusion(proof:SameShape(Here, Unknown)), Unknown, Unknown) in
    Prepared($target, $target == $checked, $send(@For($bad, 60000)))

# Both equations give eight. The earlier proof still identifies its own program.
warmer :: Nat -> Nat
def warmer($n):
    $n + 1
bind!(&before, prove(@warmer(7)))
remove-atom(&self, `=`{warmer{$n}, $n + 1})
add-atom(&self, `=`{warmer{$n}, 1 + $n})
let* Certified($checker, has($proof, $old, $a)) = &before,
     Certified($page, has($next, $new, $b)) = prove(@warmer(7)),
     Inferred($name, has($p, $term, $type)) = theory:infer($checker, @has($proof), 60000) in
    Revised(warmer(7), $term == $old, $term == $new,
            type:equal(Nat, $old, $new),
            theory:check($page, @has($proof, $new, $b), 60000))
