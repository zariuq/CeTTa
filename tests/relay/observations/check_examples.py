"""Executable observation library: receivers and negative controls."""
from runner import HERE, exact, example

source = example("interface").split("!(rule?")[0]
source += """
!(import! &self observed-types (apart?))
(= (idsee $x) $x)
(= (forked) (World (Signature ((c 0) (a 0) (b 0)) ()) idsee (quote (((Pos (eq c a))) ((Pos (eq c b)))))))
!(same? (forked) a b)
!(apart? (forked) a b)
!(same? (forked) a a)
!(same? (forked) a unknown)
!(bind! &req (let (World $sig $see $ls) (chain)
    (detect:ask test $sig $ls (Neg (eq (then p q) (then q p))) 2 2)))
!(classify-page &req (Page () paused))
!(classify-page &req (Page () waiting))
!(classify-page &req (Page () complete))
!(classify-page &req (Page () (fault bad)))
"""
expected = [
    "[(Undetermined (DistinctReducts a b))]", "[(Outside (Falsified 2 2))]",
    "[(Same a)]", "[(Outside equality)]", "[(Pending budget)]",
    "[(Pending dependency)]", "[(NoneOfSize 2)]", "[(Undetermined (Page () (fault bad)))]",
]
exact("boundaries", source, expected)
exact("bare page", example("interface").split("!(rule?")[0] + "!(classify-page 2 (Page () complete))",
      ["[(Undetermined coverage)]"])
exact("scope and witness", example("evidence").split("!(prove-lawful")[0]+"""
!(import! &self observed-evidence (subtype-evidence typed-evidence))
!(bind! &proof (subtype-evidence (plans) Consented Asks))
!(check-evidence (Subset (plans) Consented Asks) &proof)
!(check-evidence (Subset (plans) Asks Consented) &proof)
!(let (Evidence $a $d $p $t) &proof
    (check-evidence (Subset (plans) Consented Asks) (Evidence Proved $d $p $t)))
!(let (Evidence $a $d $p $t) &proof
    (check-evidence (Subset (plans) Consented Asks) (Evidence (Refuted act) $d $p $t)))
!(let (Evidence $a $d $p $t) &proof
    (check-evidence (Subset (plans) Consented Asks) (Evidence $a $d () Unit)))
!(let (Evidence $a $d $p $t) (typed-evidence (plans) hurry Consented Consented)
    (check-evidence (Maps (plans) hurry Consented Consented)
      (Evidence (Refuted (then ask act) gives ask) $d $p $t)))
""", [
    "[(Checked (Refuted done) (Declarations 12))]",
    "[(NotChecked (Refuted done))]", "[(NotChecked Proved)]",
    "[(NotChecked (Refuted act))]", "[(NotChecked (Refuted done))]",
    "[(NotChecked (Refuted (then ask act) gives ask))]",
])
for name in ("plans", "evidence", "interface", "stamp", "endless", "notebook", "gaps"):
    exact(name, example(name), (HERE / (name + ".out")).read_text().splitlines(), seconds=200)
exact("receivers", (HERE / "receivers.metta").read_text(), (HERE / "receivers.out").read_text().splitlines(),
      seconds=200)

# Importing memory adds memory:... and nothing else. Names of the program,
# also those the library uses inside, keep their meaning in both orders.
own = """
(= (rules) (quote ((= (back (go $x)) $x) (= (back (never)) (never)))))
(= (back $x) mine)
(= (fold $f $z $xs) mine)
(= (reverse $xs) mine)
(= (gc:search $x) mine)
(= (Named $x $y) mine)
(= (can-forget? $x) mine)
"""
asked = """
!(fold + 0 (1 2 3))
!(reverse (1 2 3))
!(gc:search 1)
!(Named a b)
!(can-forget? a)
!(back (go (never)))
!(check:law a b)
!(observe:refute a 3)
!(mem:forget 7)
!(memory:gaps (memory:keep (rules) (quote ((go (never)))) s 20))
"""
bring = "!(import! &self memory)\n"
kept = ["[mine]"] * 6 + ["[(check:law a b)]", "[(observe:refute a 3)]", "[(mem:forget 7)]"]
exact("names, import first", bring + own + asked, kept + ["[((go s1))]"])
exact("names, import last", own + bring + asked, kept + ["[((go s1))]"])
exact("names, no import", own + asked.rsplit("!(memory:gaps", 1)[0] + "!(memory:gaps nothing)\n",
      kept + ["[(memory:gaps nothing)]"])

exact("admission of exported statements", example("evidence").split("!(prove-lawful")[0]+"""
!(import! &self observed-evidence (subtype-evidence typed-evidence))
(= (skip-some done) done)
(= (skip-some ask) Skip)
(= (skip-some act) act)
(= (skip-some (then $a $b)) done)
(= (skip-some (both $a $b)) done)
(= (skip-some-world) (let (World (Signature $fs $ps) $see $laws) (plans)
                      (World (Signature $fs ()) skip-some ())))
!(subtype-evidence (skip-some-world) Any Any)
!(subtype-evidence (plans) (Before hurry Consented) Consented)
!(typed-evidence (plans) missing Any Asks)
""", ["[(Outside fragment)]"] * 3)
