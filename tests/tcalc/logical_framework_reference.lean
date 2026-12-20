module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public meta import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import TCalcSpec.Core
public meta import TCalcSpec.Text
public import Lean.Elab.Term.TermElabM
meta import Lean.Elab.Term.TermElabM

/-! Inspect premises in the actual authored dependent rules before instantiation. -/

open TCalcSpec TCalcSpec.Text TCalcSpec.Theory TCalcSpec.HigherOrder
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader

set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
set_option autoImplicit false

meta section

open Lean Elab Term

deriving instance ToExpr for TCalcSpec.Term
deriving instance ToExpr for TCalcSpec.Sets.Carrier
deriving instance ToExpr for RuleKind
deriving instance ToExpr for PaperPrem
deriving instance ToExpr for PaperRule

elab "writtenRules " path:str : term => do
  let directory := (System.FilePath.mk (← getFileName)).parent.getD "."
  let emitted ← IO.getEnv "TCALC_AUTHORED_PROOF_RULES"
  let file := (emitted.map System.FilePath.mk).getD (directory / path.getString)
  let source ← IO.FS.readFile file
  let .ok entries := readFile source | throwError "could not read the authored inference rules"
  let some rules := decodeRules (.spine "cons" "nil") entries
    | throwError "could not decode the authored inference rules"
  return toExpr rules

end

private def authored : List PaperRule := writtenRules "logical_framework/dependent.tcalc"

private def fromModule : Bool := (authored.head?.map (·.name)) == some "SortIntro"

theorem ruleOrigins : authored.map (·.name) =
    (if fromModule then ["SortIntro", "Constant", "Product", "Abstraction", "Application", "Beta",
      "Universe", "ProductType", "ProductKind", "NatType", "FamilyType", "ZeroType", "OneType"]
    else ["Sort", "Constant", "Pi", "Lam", "App", "Beta"]) := by
  decide +kernel

private noncomputable def beta : PaperRule := authored[5]'(by decide +kernel)
private noncomputable def lam : PaperRule := authored[3]'(by decide +kernel)

private def object (head : String) (arguments : List Term) : Term :=
  if fromModule then .app "," (.str head :: arguments) else .app head arguments

private def sort (l : Term) : Term := object "Sort" [l]
private def typed (term type : Term) : Term := .app "typing" [term, type]
private def requiresType (term type : Term) : PaperPrem := .atom "typing" [term, type]
private def applied (function argument : Term) : Term := .app "@apply" [function, argument]
private def localFamily : String := if fromModule then "typing" else "Local"
private def productSort : String := if fromModule then "productSort" else "product-sort"

private theorem betaPremises : beta.prems =
    [requiresType (.loc 0) (sort (.loc 1)), requiresType (.loc 2) (.loc 0),
      .fresh 3 [.withAssump localFamily [.loc 3, .loc 0]
        [requiresType (applied (.loc 4) (.loc 3)) (applied (.loc 5) (.loc 3)),
         requiresType (applied (.loc 5) (.loc 3)) (sort (.loc 6))]],
      .atom productSort [.loc 1, .loc 6, .loc 7]] := by
  rfl

private theorem lambdaPremises : lam.prems =
    [requiresType (.loc 0) (sort (.loc 1)),
      .fresh 2 [.withAssump localFamily [.loc 2, .loc 0]
        [requiresType (applied (.loc 3) (.loc 2)) (applied (.loc 4) (.loc 2)),
         requiresType (applied (.loc 4) (.loc 2)) (sort (.loc 5))]],
      .atom productSort [.loc 1, .loc 5, .loc 6]] := by
  rfl

private theorem betaConclusion : beta.concls = [.app "beta"
    [object "App" [object "Lam" [.loc 0, .lam (applied (.loc 4) (.bvar 0))], .loc 2],
     applied (.loc 4) (.loc 2), applied (.loc 5) (.loc 2)]] := by
  rfl

private def familyHead (name : String) : String := if name = localFamily then "typing" else name

private theorem betaArgumentPosition {bound : Nat} {assignment : HOSolution}
    {premises : List (ScopedPrem String Term)}
    (written : PremListInst (fun _ => False) familyHead beta.isWild bound assignment beta.prems premises) :
    premises[1]? = some (.req (typed (hoSW assignment 0 (.loc 2)) (hoSW assignment 0 (.loc 0)))) := by
  rw [betaPremises] at written
  cases written with
  | cons domain tail =>
    cases domain
    cases tail with
    | cons argument rest =>
      cases argument
      rfl

/-- The typed argument is the actual argument of the concluded redex, even when the body erases it. -/
theorem betaChecksItsArgument {ruleInstance : ScopedInst String Term}
    (written : InferInst (fun _ => False) familyHead beta ruleInstance) :
    ∃ domain body argument result type,
      ruleInstance.concl = .app "beta" [object "App" [object "Lam" [domain, body], argument], result, type] ∧
      ruleInstance.prems[1]? = some (.req (typed argument domain)) := by
  obtain ⟨c, assignment, _, _, singleton, _, premises, conclusion⟩ := written
  rw [betaConclusion] at singleton
  cases singleton
  refine ⟨hoSW assignment 0 (.loc 0), hoSW assignment 0 (.lam (applied (.loc 4) (.bvar 0))),
    hoSW assignment 0 (.loc 2), hoSW assignment 0 (applied (.loc 4) (.loc 2)),
    hoSW assignment 0 (applied (.loc 5) (.loc 2)), ?_, betaArgumentPosition premises⟩
  exact conclusion

private theorem typingUnderLocal {R : ScopedInst String Term → Prop} {Γ : List (String × Term)}
    {key domain body result : Term}
    (checked : SPremDerivable R Γ (.withAssump localFamily (typed key domain) (.req (typed body result)))) :
    SDerivable R ((localFamily, typed key domain) :: Γ) (typed body result) := by
  cases checked with
  | withAssump child => cases child with | req proof => exact proof

private def openedLambda (assignment : HOSolution) (name : Nat) : Term → Term :=
  hoSW (updLoc assignment 2 (freshAtom name)) 0

private theorem openedDemands {assignment : HOSolution} {k : Nat} {children : List (ScopedPrem String Term)}
    (written : PremListInst (fun _ => False) familyHead lam.isWild (k + 1)
      (updLoc assignment 2 (freshAtom k))
      [.withAssump localFamily [.loc 2, .loc 0]
        [requiresType (applied (.loc 3) (.loc 2)) (applied (.loc 4) (.loc 2)),
         requiresType (applied (.loc 4) (.loc 2)) (sort (.loc 5))]] children) :
    let a := typed (freshAtom k) (hoSW assignment 0 (.loc 0))
    let t := openedLambda assignment k
    .withAssump localFamily a (.req (typed (t (applied (.loc 3) (.loc 2))) (t (applied (.loc 4) (.loc 2))))) ∈ children ∧
    .withAssump localFamily a (.req (typed (t (applied (.loc 4) (.loc 2))) (t (sort (.loc 5))))) ∈ children := by
  cases written with
  | cons assumptions noMore =>
    cases noMore
    cases assumptions with
    | withAssump inner =>
      cases inner with
      | cons body after =>
        cases body
        cases after with
        | cons type last =>
          cases type
          cases last
          simp [typed, familyHead, openedLambda, hoSW, hoSWKey, updLoc, freshAtom, hoLift]

/-- Both premises of the actual lambda rule use a single fresh name and its declared type. -/
theorem lambdaChecksBodyAndTypeAtOneOpening {R : ScopedInst String Term → Prop}
    {Γ : List (String × Term)} {bound : Nat} {assignment : HOSolution}
    {premises : List (ScopedPrem String Term)}
    (written : PremListInst (fun _ => False) familyHead lam.isWild bound assignment lam.prems premises)
    (checked : ∀ premise ∈ premises, SPremDerivable R Γ premise) :
    ∃ excluded : List Nat, ∀ k ≥ bound, k ∉ excluded →
      let x := freshAtom k
      let atName := openedLambda assignment k
      let scope := (localFamily, typed x (hoSW assignment 0 (.loc 0))) :: Γ
      SDerivable R scope (typed (atName (applied (.loc 3) (.loc 2))) (atName (applied (.loc 4) (.loc 2)))) ∧
      SDerivable R scope (typed (atName (applied (.loc 4) (.loc 2))) (atName (sort (.loc 5)))) := by
  rw [lambdaPremises] at written
  cases written with
  | cons domain tail =>
    cases tail with
    | cons binder suffix =>
      cases binder with
      | fresh opened =>
        obtain ⟨avoid, together⟩ := (freshBlock_iff _).mp
          (fun p member => checked p (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl member)))))
        refine ⟨avoid, fun k fresh outside => ?_⟩
        have demands := openedDemands (opened k fresh)
        obtain ⟨first, firstRead⟩ := List.mem_ofFn.mp demands.1
        obtain ⟨second, secondRead⟩ := List.mem_ofFn.mp demands.2
        exact ⟨typingUnderLocal (firstRead ▸ together k outside first),
               typingUnderLocal (secondRead ▸ together k outside second)⟩

#print axioms ruleOrigins
#print axioms betaChecksItsArgument
#print axioms lambdaChecksBodyAndTypeAtOneOpening
