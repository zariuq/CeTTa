import TCalcSpec.HigherOrder

/-! Scoped equation contracts on the terms of the executable specification.
    The frame decides a tell. A read may rule out an impossible tell before
    forking that frame. Neither operation grants permission to publish. -/

namespace CeTTa.ScopedInversion

open TCalcSpec TCalcSpec.HigherOrder

structure Occurrence where
  depth : Nat
  args : List Term
  value : Term

def Fits (body : Term) (site : Occurrence) : Prop :=
  hoSubst (hoBetaMap site.depth site.args) body = site.value

/-- A name supplied by the opening cannot already occur in a visible body. -/
private theorem avoids {lv : HOScope} {x : VarKey} {d : Nat} {args : List Term}
    (pat : HOPatArgs lv d x args) {body : Term} (visible : HONamesBelow lv (lv.var x) body)
    (m j : Nat) (image : hoBetaMap d args j = .name m) : hoHasName m body = false := by
  cases h : hoHasName m body with
  | false => rfl
  | true => exact (Nat.not_le_of_lt (hoBetaMap_name pat image) (visible m h)).elim

/-- Invert the first occurrence of one unknown. Reopening its result at
    every remaining occurrence is necessary and sufficient for a common
    visible body. Later openings may permute arguments and change depth. -/
theorem repeated_iff {lv : HOScope} {x : VarKey} {first : Occurrence}
    (pat : HOPatArgs lv first.depth x first.args) {body : Term}
    (inverse : hoUnren (hoSpineInv first.depth first.args) (hoNameInv first.args)
      x first.value = some body) (visible : HONamesBelow lv (lv.var x) body)
    (others : List Occurrence) :
    (∀ site ∈ others, Fits body site) ↔
      ∃ candidate, HONamesBelow lv (lv.var x) candidate ∧
        ∀ site ∈ first :: others, Fits candidate site := by
  have original : Fits body first :=
    (hoUnren_spec _ _ _ x (hoSpineInv_spec first.depth first.args)
      (hoNameInv_spec first.depth first.args) _ _ inverse).symm
  constructor
  · intro rest
    refine ⟨body, visible, ?_⟩
    simpa only [List.forall_mem_cons] using And.intro original rest
  · rintro ⟨candidate, safe, fits⟩
    have same := hoSubst_inj _ (hoBetaMap_atoms _ pat.atoms) (hoBetaMap_inj pat)
      candidate body (avoids pat safe) (avoids pat visible)
      ((fits first List.mem_cons_self).trans original.symm)
    subst candidate
    exact fun site member => fits site (List.mem_cons_of_mem _ member)

/-- Project one head onto the other only when all required arguments
    can be read in the first scope. The dropped arguments are immaterial. -/
theorem projection_iff {lv : HOScope} {x y : VarKey} {d : Nat} {xs ys projection : List Term}
    {a b : Term} (pat : HOPatArgs lv d x xs) (level : lv.var y ≤ lv.var x)
    (va : HONamesBelow lv (lv.var x) a) (vb : HONamesBelow lv (lv.var y) b)
    (read : hoReadSpine lv.name (lv.var x) xs ys = some projection) :
    hoSubst (hoBetaMap d xs) a = hoSubst (hoBetaMap d ys) b ↔
      a = hoSubst (hoBetaMap xs.length projection) b := by
  constructor
  · intro h
    exact (hoDirectSpine_recovers pat level va vb read h).2.2.symm
  · intro h
    obtain ⟨rfl, available⟩ := hoReadSpine_spec _ _ _ _ _ read
    rw [h]
    exact hoProjection_apply (lv := lv) (d := d) available b

inductive Rigid : Term → Prop where
  | index (i) : Rigid (.bvar i)
  | code (i) : Rigid (.code i)
  | str (s) : Rigid (.str s)
  | lam {b} : Rigid b → Rigid (.lam b)
  | app {f args} : hoFlexSide (.app f args) = false →
      (∀ a ∈ args, Rigid a) → Rigid (.app f args)

theorem Rigid.fixed {a : Term} (rigid : Rigid a) (σ : HOSolution) (d : Nat) : hoSW σ d a = a := by
  induction rigid generalizing d with
  | index | code | str => simp [hoSW]
  | lam _ ih => simp [hoSW, ih]
  | app head _ ih =>
    rw [hoSW_rigid_app σ d head, hoSWList_eq_map]
    exact congrArg _ (List.map_congr_left (fun x mem => ih x mem d) |>.trans (List.map_id _))

theorem rigid_clash {a b : Term} (ra : Rigid a) (rb : Rigid b) (ne : a ≠ b)
    (σ : HOSolution) (d : Nat) : hoSW σ d a ≠ hoSW σ d b := by
  rwa [ra.fixed, rb.fixed]

/-- A read may discard the entire occurrence before allocating a branch.
    Siblings of the distinguishing argument may still contain unknowns. -/
theorem rigid_argument_clash {f : String} {xs ys : List Term}
    (left : hoFlexSide (.app f xs) = false) (right : hoFlexSide (.app f ys) = false)
    {i : Nat} {a b : Term} (atLeft : xs[i]? = some a) (atRight : ys[i]? = some b)
    (ra : Rigid a) (rb : Rigid b) (ne : a ≠ b) (σ : HOSolution) (d : Nat) :
    hoSW σ d (.app f xs) ≠ hoSW σ d (.app f ys) := by
  rw [hoSW_rigid_app σ d left, hoSW_rigid_app σ d right, hoSWList_eq_map, hoSWList_eq_map]
  intro eq
  have point := congrArg (fun args : List Term => args[i]?) (Term.app.inj eq).2
  simp only [List.getElem?_map, atLeft, atRight, Option.map_some, Option.some.injEq] at point
  exact rigid_clash ra rb ne σ d point

/-- Syntactic inequality in an open argument alone cannot justify a skip. -/
example (d : Nat) : ∃ σ : HOSolution,
    hoSW σ d (.app "P" [.var 0]) = hoSW σ d (.app "P" [.code 1]) := by
  refine ⟨fun _ => some (.code 1), ?_⟩
  simp [hoSW, hoSWList, hoSWKey, hoLift, shiftBVar, hoSWAppFrom]

example : Fits (.bvar 1) ⟨2, [.bvar 0, .bvar 1], .bvar 0⟩ ∧
    Fits (.bvar 1) ⟨3, [.bvar 2, .bvar 0], .bvar 2⟩ := by simp [Fits, hoSubst, hoBetaMap, List.getD]
example : ¬ Fits (.bvar 1) ⟨2, [.bvar 1, .bvar 0], .bvar 0⟩ := by simp [Fits, hoSubst, hoBetaMap, List.getD]

/-- The identifiers of openings increase in creation order. Sibling
    identifiers can have gaps. Only parent links express ancestry. -/
structure Openings where
  parent : Nat → Nat
  earlier : ∀ i, i ≠ 0 → parent i < i

namespace Openings

variable (t : Openings)

inductive Visible (tree : Openings) (name : Nat) : Nat → Prop where
  | here : Visible tree name name
  | inheritName {scope} : scope ≠ 0 → Visible tree name (tree.parent scope) → Visible tree name scope

theorem order {name scope} (h : t.Visible name scope) : name ≤ scope := by
  induction h with
  | here => exact Nat.le_refl _
  | @inheritName s nz _ ih => exact Nat.le_trans ih (Nat.le_of_lt (t.earlier s nz))

theorem ascend {n s} (lt : n < s) : t.Visible n s ↔ t.Visible n (t.parent s) := by
  constructor
  · intro h
    cases h with
    | here => exact (Nat.lt_irrefl _ lt).elim
    | inheritName _ witness => exact witness
  · exact .inheritName (by omega)

def shared (tree : Openings) (a b : Nat) : Nat :=
  if a = b then a
  else if a > b then shared tree (tree.parent a) b
  else shared tree a (tree.parent b)
termination_by a + b
decreasing_by
  · have := tree.earlier a (by omega)
    omega
  · have := tree.earlier b (by omega)
    omega

/-- The parent walk preserves exactly the common support of the two uses. -/
theorem shared_iff (n a b : Nat) :
    t.Visible n (t.shared a b) ↔ t.Visible n a ∧ t.Visible n b := by
  rw [shared]
  split
  · subst b
    simp
  · split
    · rw [shared_iff]
      exact and_congr_left fun hb => (t.ascend (Nat.lt_of_le_of_lt (t.order hb) (by omega))).symm
    · rw [shared_iff]
      exact and_congr_right fun ha => (t.ascend (Nat.lt_of_le_of_lt (t.order ha) (by omega))).symm
termination_by a + b
decreasing_by
  · have := t.earlier a (by omega)
    omega
  · have := t.earlier b (by omega)
    omega

theorem all_uses (n first : Nat) (uses : List Nat) :
    t.Visible n (uses.foldl t.shared first) ↔ ∀ s ∈ first :: uses, t.Visible n s := by
  induction uses generalizing first with
  | nil => simp
  | cons s rest ih =>
    rw [List.foldl_cons, ih]
    simp only [List.forall_mem_cons, shared_iff, and_assoc]

private def siblings : Openings where
  parent i := if i > 1 then 1 else 0
  earlier := by intro i nz; split <;> omega

example : siblings.Visible 1 (siblings.shared 2 3) ∧ ¬ siblings.Visible 2 3 := by
  constructor
  · rw [shared_iff]
    exact ⟨.inheritName (by decide) .here, .inheritName (by decide) .here⟩
  · rw [ascend _ (by decide : 2 < 3)]
    intro h
    have := siblings.order h
    exact (by decide : ¬ 2 ≤ 1) this

end Openings

/- Each alternative cites a complete history for the same answer in
   the same context. A completed check returns true or false. A history
   still missing a type has no verdict. A budget cut stops the run before
   it can replace the witness. -/
namespace Histories

variable {α : Type} (check : α → Option Bool)

def prefer (old next : α) : α :=
  match check old, check next with
  | some true, _ => old
  | _, some true | some false, none => next
  | _, _ => old

/-- A provisional witness can be used without ever hiding a later
    checked proof. The first checked proof wins, including ties. -/
theorem first_checked (first : α) (rest : List α) :
    let answer := rest.foldl (prefer check) first
    (if check answer = some true then some answer else none) =
      (first :: rest).find? (fun p => check p == some true) := by
  induction rest generalizing first with
  | nil => by_cases a : check first = some true <;> simp [a]
  | cons next rest ih =>
    rw [List.foldl_cons]
    have tail := ih (prefer check first next)
    dsimp only at tail ⊢
    rw [tail]
    cases a : check first with
    | none =>
      cases b : check next with
      | none => simp [prefer, a, b]
      | some v => cases v <;> simp [prefer, a, b]
    | some v =>
      cases v
      · cases b : check next with
        | none => simp [prefer, a, b]
        | some u => cases u <;> simp [prefer, a, b]
      · simp [prefer, a]

/-- The caller and the cited sequents share a single assignment of sorts.
    A repeated requirement may be removed from this test. Ordering of
    witnesses and work are separate observations. -/
theorem same_callers [BEq α] [LawfulBEq α] {Γ : Type}
    {left right : List α} (same : left.eraseDups = right.eraseDups)
    (formed : Γ → α → Prop) (caller : List α) (scope : Γ) :
    (∀ s ∈ left ++ caller, formed scope s) ↔
      (∀ s ∈ right ++ caller, formed scope s) := by
  have membership (s : α) : s ∈ left ↔ s ∈ right := by
    rw [← List.mem_eraseDups, same, List.mem_eraseDups]
  simp only [List.mem_append, membership]

/-- Test one bit of the union of the sequents' fingerprints. The bit
    may collide on any number of sequents. Only a difference separates. -/
theorem mask_separates [BEq α] [LawfulBEq α] {xs ys : List α}
    (bit : α → Bool) (different : xs.any bit ≠ ys.any bit) :
    xs.eraseDups ≠ ys.eraseDups := by
  intro same
  apply different
  have membership (s : α) : s ∈ xs ↔ s ∈ ys := by
    rw [← List.mem_eraseDups, same, List.mem_eraseDups]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, membership]

example : [1, 2].any (· == 1) = [1, 3].any (· == 1) ∧
    [1, 2].eraseDups ≠ [1, 3].eraseDups := by decide

/-- Each branch is consistent on its own. Only one can be extended by
    the caller's result sort at the shared name. -/
example :
    (∃ type : Nat → String, type 0 = "Other") ∧
    (∃ type : Nat → String, type 0 = "Point" ∧ type 0 = "Point") ∧
    ¬ (∃ type : Nat → String, type 0 = "Other" ∧ type 0 = "Point") := by
  refine ⟨⟨fun _ => "Other", rfl⟩, ⟨fun _ => "Point", rfl, rfl⟩, ?_⟩
  rintro ⟨_, a, b⟩
  exact (by decide : "Other" ≠ "Point") (a.symm.trans b)

end Histories

#print axioms Histories.mask_separates
#print axioms Histories.same_callers
#print axioms Histories.first_checked
#print axioms Openings.all_uses
#print axioms repeated_iff
#print axioms projection_iff
#print axioms rigid_clash
#print axioms rigid_argument_clash
end CeTTa.ScopedInversion
