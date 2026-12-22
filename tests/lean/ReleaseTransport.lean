import Init

namespace Eliminate

def impossible (_ _ : Nat) : Prop := False

theorem saved : Acc impossible 0 := Acc.intro 0 (fun _ h => False.elim h)

noncomputable def cost (h : Acc impossible 0) : Nat :=
  Nat.mul (Nat.add (@Acc.rec Nat impossible (fun _ _ => Nat) (fun _ _ _ => 7) 0 h) 2) 3

theorem via : cost saved = 27 :=
  @Eq.rec (Acc impossible 0) (Acc.intro 0 (fun _ h => False.elim h))
    (fun h _ => cost h = 27) (Eq.refl 27) saved (Eq.refl saved)

#print axioms via

end Eliminate
