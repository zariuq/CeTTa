"""Proof identity, conflict and operational kinds of missing answers."""
from runner import example, exact

exact("support and edits", example("support"), [
    "[(Because (Both (Both (Given 0) (Given 1)) (Given Opposite)))]",
    "[(Paths 2 ((0 1 Opposite)))]",
    "[(Paths 0 ((0 1 Opposite)))]",
    "[(Paths 1 ((1 2 Opposite) (0 1 Opposite)))]",
    "[(Withdrawn ((Missing 4 (0)) (Missing 5 (4))))]",
    "[(Checked Superposition)]",
])
exact("conflicting proofs", """!(import! &self mixed)
!(import-as! &self model-reading reading)
!(import! &self observe)
!(import! &self why)
(= (ask-signed $lit)
   (observe:ask inconsistent (Signature ((a 0)) ((p 1) (q 1)))
     (quote (((Pos (p a))) ((Neg (p a))))) () Entails $lit))
!(bind! &yes (ask-signed (Pos (p a))))
!(bind! &no (why:opposite &yes))
(= (direct $q $i)
   (let* (((Reading $r $sig $xs () Entails $lit) $q)
          ($roots (reading:counter $xs $lit))
          ((Extended $ls $proof) (mixed:submit $sig $roots () (Resolve $i 0 2 0))))
     (reading:seal $q $sig $roots $ls 3000000)))
!(bind! &a (direct &yes 0))
!(bind! &b (direct &no 1))
!(let (Lanes $q $ls) (why:lanes &yes (&a &a &b) 3000000) (BothSides $ls))
!(let (Lanes $q $ls) (why:lanes (ask-signed (Pos (q a))) (&a &b) 3000000)
    (Unrelated $ls))
""", [
    "[(BothSides ((For (Both (Given 0) (Given Opposite))) (For (Both (Given 0) (Given Opposite))) (Opposed (Both (Given 1) (Given Opposite)))))]",
    "[(Unrelated ((Unverified (Rejected stale)) (Unverified (Rejected stale))))]",
])
exact("earlier closure", """!(import-as! &self model-reading reading)
!(import! &self observe)
!(bind! &rq (observe:ask r (Signature ((c 0)) ((p 1))) (quote (())) () Entails (Pos (p c))))
!(let $p (reading:start &rq 0 3000000) (reading:replay &rq $p 3000000))
""", ["[(Checked Superposition)]"])
exact("no value", example("silence"), [
    "[(Payload query ())]", "[(Payload unit (()))]", "[(Payload list (()))]",
    "[(Payload diagnostic ((Error bad)))]", "[(Payload call ((uninterpreted z)))]",
    "[(Payload option (None))]", "[(Payload datum (Empty))]", "[(Payload unit (() ()))]",
    "[(Neither ())]", "[(Rejected interpretation)]", "[(Page () paused)]",
    "[(Both (Page () waiting) (Page (42) complete))]", "[(Typed (Sort 0))]",
    "[(Rejected type-mismatch (type:check () VoidProof))]", "[(Checked (Pi VoidProof Unit))]",
    "[(Payload open ())]", "[(Payload open (token))]",
    "[(Page () (fault (Error (add-atom &notes (Spent unpaid)) ReadOnlyCollection)))]",
    "[dfs]", "[(Page () paused)]", "[(Page (red) more)]", "[fifo]",
    "[(Page (blue) complete)]", "[(Payload payments (blue red))]",
])
