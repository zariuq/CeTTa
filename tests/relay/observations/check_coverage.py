"""An empty prefix and a complete absence certificate are different."""
from runner import exact, example

exact("ranked tables", """!(import! &self clauses (eq))
!(import! &self detect)
(= (switch $lo $hi)
    (detect:ask rev1 (Signature ((c 0) (s 1)) ())
      (quote (((Pos (eq (s (s $x)) $x))) ((Neg (eq (s $x) $x)))))
      (Neg (eq (s c) c)) $lo $hi))
!(bind! &odd (switch 3 3))
!(bind! &any (switch 1 3))
!(bind! &part (detect:search &odd 1))
!(bind! &full (detect:resume &odd &part 80))
!(detect:replay &odd &part)
!(detect:replay &odd &full)
!(detect:replay &any &full)
!(detect:replay &any (detect:search &any 81))
!(let (Evidence $q (Cover $rows)) &full (detect:replay &odd (Evidence $q (Cover (cdr-atom $rows)))))
!(detect:replay &odd (Evidence &odd (Cover ())))
!(detect:resume &any &part 2)
!(detect:replay &odd (Evidence &odd (Page () paused)))
!(detect:replay &odd (Evidence &odd (Page () (fault bad))))
!(let (Evidence $q (Tables $s $cs $end $i $j $rev)) &part
    (detect:replay &odd (Evidence $q (Tables $s () $end $i $j $rev))))
!(let (Evidence $q (Tables $s $cs $end $i $j $rev)) &part
    (detect:replay &odd (Evidence $q (Tables $s $cs $end $i 81 $rev))))
!(switch 3 2)
!(switch 0 3)
""", [
    "[(Pending budget)]", "[(Absent (Sizes 3 3) 81)]", "[(Rejected stale)]", "[(Found 2 5)]",
    "[(Rejected coverage)]", "[(Rejected coverage)]", "[(Rejected stale)]",
    "[(Rejected evidence)]", "[(Rejected evidence)]", "[(Rejected basis)]",
    "[(Rejected cursor)]", "[(Outside interval)]",
    "[(Outside interval)]",
])

exact("reachable states", """!(import-as! &self finite-memory mem)
!(import! &self detect)
(= (scan z) even)
(= (scan (s even)) odd)
(= (scan (s odd)) even)
(= (scan (s unused)) unused)
(= (Odd $x) (== $x odd))
(= (Ghost $x) (== $x unused))
(= (numbers) (World (quote (Signature ((z 0) (s 1)) ((Ghost 1) (Odd 1)))) scan ()))
!(bind! &v (mem:question r (numbers) (quote (Odd Ghost))))
!(bind! &p (mem:propose &v))
!(detect:observe &v &p Ghost True)
!(detect:observe &v &p Odd True)
!(detect:observe &v &p Asks False)
!(let (Image $asked $ns $s $m $t $pairs) &p
    (detect:observe &v (Image $asked (cdr-atom $ns) $s $m $t $pairs) Ghost True))
""", [
    "[(Absent (Reachable r Ghost True) 2)]", "[(Example (s z))]",
    "[(Outside predicate)]", "[(Rejected generation)]",
])

interface = example("interface")
letters, = [l for l in interface.splitlines() if l.startswith("(= (letters)")]
exact("size two versus three", interface.split("!(rule?")[0] + letters + """
(= (no-commute $size)
   (let (World $sig $see $laws) (chain)
     (detect:ask r $sig $laws (Neg (eq (then p q) (then q p))) $size $size)))
!(bind! &two (no-commute 2))
!(bind! &three (no-commute 3))
!(detect:replay &two (detect:search &two 128))
!(detect:replay &two (Evidence &two (Candidate (letters))))
!(detect:replay &three (Evidence &three (Candidate (letters))))
""", ["[(Absent (Sizes 2 2) 128)]", "[(Rejected size)]", "[(Found 3 34)]"])
