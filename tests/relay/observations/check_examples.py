"""Executable observation library: receivers and negative controls."""
from runner import HERE, exact, example

source = example("interface").split("!(rule?")[0]
source += """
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
for name in ("plans", "evidence", "interface", "stamp", "endless", "notebook"):
    exact(name, example(name), (HERE / (name + ".out")).read_text().splitlines(), seconds=200)

exact("admission of exported statements", example("evidence").split("!(prove-lawful")[0]+"""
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
