# Moving a path to a larger type also changes what its second field proves.
import!(&self, theory)
import!(&self, article)
bind!(&question,
    let* $A = @Id(Sort(0), Nat, Nat),
         $B = @Id(Sort(1), Nat, Nat) in
        @translate(fn(p, $A, Pair(p, Refl(p))),
                   Pi(p, $A, Sigma(q, $B, Id($B, q, p)))))

def carry($q):
    let* Derived(ExplicitPaths, $claim, $article) = theory:propose(ExplicitPaths, $q, 500000),
         Certified(ExplicitPathsProofs, $statement) = article:export(ExplicitPaths, $claim, $article, 500000),
         translate($proof, $term, $type, $value, $target) = $statement in
        @Route($proof, $term, $type, $value, $target)

# All four translations compute the same pair on reflexivity.
bind!(&routes, collapse(carry(&question)))
let* $values = map-atom(&routes, Route($p, $x, $a, $u, $b),
                        type:normal(App(Ann($b, $u), Refl(Nat)))),
     $distinct = unique-atom($values) in
    Results(size-atom(&routes), size-atom($distinct), car-atom($distinct))

# Recover each statement from its proof, then try the other translations.
map-atom(&routes, Route($p, $x, $a, $u, $b),
    theory:infer(ExplicitPathsProofs, @translate($p), 500000)
    == @Inferred(ExplicitPathsProofs, translate($p, $x, $a, $u, $b)))
map-atom(&routes, Route($p, $x, $a, $u, $b),
    map-atom(&routes, Route($other, $y, $d, $v, $c),
        car-atom(theory:check(ExplicitPathsProofs, @translate($p, $x, $a, $v, $c), 500000))))
