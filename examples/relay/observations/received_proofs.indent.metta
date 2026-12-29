import!(&self, checker)
import!(&self, article)

# Only the proof is sent.
bind!(&proof,
    let* $q = article:question(&self, @fn{x, Nat, fn{y, Nat, Refl{x}}}, 3),
         Certified{DependentProofs, has{$p, $t, $a}} = article:certify(Dependent, $q, 60000) in $p)

let* Ready{$ask} = checker:open(DependentProofs),
     $p = &proof,
     $early = [$ask, @Infer{has{$p}, 0}],
     Inferred{$page, has{$w, $term, $type}} = [$ask, @Infer{has{$p}, 250000}],
     $other = @fn{x, Nat, fn{y, Nat, Refl{y}}} in
    Result($early, Has($term, $type), SameProof($w == $p),
           [$ask, @For{has{$p, $other, $type}, 250000}])
