import!(&self, checker)
import!(&self, article)
import-as!(&self, mathematics, math)
import!(&self, image)
sample :: Definition{Nat, zero}

# Save just the proof. Stop each search after learning the type.
bind!(&reader, checker:open(DependentProofs))
bind!(&proof, let* $q = article:question(&self, @Ref{sample}, 3),
    Certified{DependentProofs, has{$p, $term, $type}} = article:certify(Dependent, $q, 60000) in
    $p)
bind!(&source, math:freeze())
bind!(&home, search(amb(type:infer(Ref(sample)), type:elaborate(Ref(sample)))))
bind!(&saved,
    module:search(&source, @amb{type:infer{Ref{sample}}, type:elaborate{Ref{sample}}}))
take(&home, 1)
take(&saved, 1)
bind!(&cut, image:work(&saved))

# An unrelated addition invalidates the search in the home Space.
add-atom(&self, @`:`{extra, Definition{Nat, succ{zero}}})
let* Ready{$ask} = &reader, $p = &proof,
    has{$x, $t} = article:question(&self, @Ref{sample}, 3) in
    Extended(take(&home, 1), type:infer(Ref(extra)), take(&saved, 1),
             [$ask, @For{has{$p, $x, $t}, 250000}])

# Restore the old work and test both proofs on the changed program.
remove-atom(&self, @`:`{sample, Definition{Nat, zero}})
add-atom(&self, @`:`{sample, Definition{Nat, succ{zero}}})
let* Ready{$ask} = &reader, $p = &proof,
    Page{[Elaborated{$a, $old}], complete} = take(image:restore-work(&cut), 1),
    Inferred{$page, has{$q, $x, $t}} = [$ask, @Infer{has{$p}, 250000}],
    $claim = article:question(&self, @Ref{sample}, 3), has{$now, $type} = $claim,
    Certified{$current, $new} = article:certify(Dependent, $claim, 60000) in
    Revised(Stored($old), Recovered($q == $p, $x == $old, $t == $a), Now($now),
            SameType($type == $t), OldProof([$ask, @For{has{$p, $now, $type}, 250000}]),
            NewProof([$ask, @For{$new, 250000}]))
