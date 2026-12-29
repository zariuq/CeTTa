import!(&self, article)
import!(&self, checker)
import!(&self, develop, [by-term, by-symmetry])
import!(&self, identity, [sym])

# The second argument is a proof about the first one.
bind!(&sensor, @Pi{n, Nat, Pi{p, Id{Nat, n, n}, Nat}})
bind!(&T, let $S = &sensor in @Pi{f, $S, Nat})

def send($value, $at):
    let $S = &sensor in @fn{f, $S, App{App{f, $value}, Refl{$at}}}

bind!(&a, send(zero, zero))
bind!(&b, send(@Ann{Nat, zero}, zero))
bind!(&c, send(@succ{zero}, @succ{zero}))
bind!(&wrong, send(@succ{zero}, zero))

let* $T = &T, $a = &a, $b = &b, $c = &c, $bad = &wrong in
    Calls(Original(car-atom(type:equal($T, $a, $b))),
          Changed(car-atom(type:check($c, $T)), car-atom(type:equal($T, $a, $c))),
          WrongEvidence(car-atom(type:check($bad, $T))))

# Keep only the proof of agreement.
bind!(&proof,
    let* $T = &T, $a = &a, $b = &b,
         Certified{DependentProofs, agrees{$p, $t, $x, $y}} =
             article:certify(Dependent, @agrees{$T, $a, $b}, 120000) in $p)

# The original proof identifies the exact calls, even when they agree.
let* Ready{$ask} = checker:open(DependentProofs), $p = &proof,
     Inferred{$page, agrees{$q, $t, $x, $y}} = [$ask, @Infer{agrees{$p}, 2000000}] in
    Recovered(SameProof($q == $p), SameType($t == &T),
              OriginalCalls($x == &a, $y == &b),
              SameText($x == $y), Reflexive(car-atom(type:equal($t, $x, $x))),
              OldProof([$ask, @For{agrees{$p, $t, $x, $x}, 2000000}]))

# Publish a proof in the other direction and inspect the exact statement.
let* $T = &T, $a = &a, $b = &b in
    by-term(&self, @same-reading{[], Id{$T, $a, $b}, Refl{$a}})
by-symmetry(&self, other-way, same-reading)
let* $T = &T, $a = &a, $b = &b,
     Definition{$target, $method} = [$d for `:`{other-way, $d} in &self] in
    Reverse($target == @Id{$T, $b, $a}, car-atom(type:check(Ref(other-way), $target)))
