module

import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.LanguageDef.TypedRowArgumentAdmission
import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonicalBinding
import Mettapedia.OSLF.MeTTaIL.GeneralEquationJobExecution

/-! A scoped equation from the same authored module that CeTTa reads. -/

open Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax GeneralExecutionAdmission
open GeneralEquationCanonicalTemplates GeneralEquationJobs GeneralEquationJobExecution

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

#module_tree "guarded_equations.module" as Guarded

private def decoded : Except Error LanguageDef := do
  let (n, v) ← applyTheory Guarded.library Guarded.«module» ["GuardedEquations"] []
  return flatten n v

private def language : LanguageDef := decoded.toOption.get (by decide +kernel)

private def permissions : Permissions where
  sites := .rootOnly
  ruleIndices := some [3]
  equationIndices := some [1]
  equationDirections := [.forward]
  includeDerivedEquations := false

private def authored : Equation := language.equations[1]'(by decide +kernel)
private def oriented : RewriteRule := ScopedEquationExecution.orientedRule authored .forward

private def binding : GeneralRuleBindingInference.BindingPlan :=
  (GeneralRuleBindingInference.compile? language oriented).get (by decide +kernel)

private def canonical : RewriteRule := normalizeRule (binding.elaborate oriented)

theorem namedSpineSurvives : RuleBinding.admittedFor canonical binding.spec = true := by
  have found : GeneralRuleBindingInference.compile? language oriented = some binding := by decide +kernel
  exact (admittedFor_normalizeRule _ _).trans (GeneralRuleBindingInference.compile_admitted found).1

private def snapshot : Snapshot :=
  let equation : Equation :=
    ⟨authored.name, canonical.typeContext, canonical.premises, canonical.left, canonical.right, canonical.bindings⟩
  ⟨{language with «equations» := language.equations.modify 1 (fun _ => equation)}, [], ⟨[], [], []⟩⟩

private def plan := compile snapshot permissions
private def term : TypeExpr := .base "Term"
private def tagged := Pattern.apply "Tagged" [.bvar 0]
private def input : Pattern := .apply "Left" [.lambda none tagged]
private def output : Pattern := .apply "Right" [.lambda none tagged]

private def selectedJob : Job := (jobs plan [] term input)[0]'(by decide +kernel)
private def request : Request := ⟨plan, [], term, input, selectedJob⟩

private theorem licensed : LicensedJob plan [] term input selectedJob :=
  (jobs_iff plan [] term input _).mp (List.getElem_mem (by decide +kernel))

private def finished := run request 200 (start request licensed)
private def answer : Answer request := finished.answers[0]'(by decide +kernel)

private def recordsScopedChild (receipt : Receipt) : Bool :=
  match receipt.premiseHistory with
  | [.child 0 0 0 scope source target [] [] [("x", captured)] [("x", retained)] []] =>
      scope == [term] && source == .apply "TestBody" [tagged] && target == .apply "Accepted" [] &&
      captured.ambient == 1 && retained.ambient == 1 && captured.body == .bvar 0 && retained.body == .bvar 0
  | _ => false

theorem closesWithScopedPremise :
    Completion plan [] term input answer.val ∧
    complete finished = true ∧ answer.val.target = output ∧ recordsScopedChild answer.val = true :=
  ⟨answer.property, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def mismatch : Pattern := .apply "Left" [.lambda none (.bvar 0)]
private def wrongJob : Job := (jobs plan [] term mismatch)[0]'(by decide +kernel)
private def wrongRequest : Request := ⟨plan, [], term, mismatch, wrongJob⟩

private theorem wrongLicensed : LicensedJob plan [] term mismatch wrongJob :=
  (jobs_iff plan [] term mismatch _).mp (List.getElem_mem (by decide +kernel))

theorem refusesBodyWithoutGuard :
    let refused := run wrongRequest 200 (start wrongRequest wrongLicensed)
    complete refused = true ∧ refused.answers = [] := by
  constructor <;> decide +kernel

private def checksScope (change : List TypeExpr → List TypeExpr) : Bool := Id.run do
  let [.scopedStep child] := canonical.premises | return false
  let some occurrence := binding.spec.occurrences.find? (fun entry => entry.site == .premise 0 0 0)
    | return false
  let some (scope, _) := GeneralRuleBindingGrammar.contextAt? language canonical.typeContext
    (change child.binders) child.resultType child.source occurrence.path | return false
  return Mettapedia.GSLT.LanguageDef.RestAwareTyping.checkStoredRowArguments language
    Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.empty scope [] binding.spec occurrence

theorem argumentSortsDistinguishScopes : checksScope id = true ∧ checksScope (fun _ => [.base "Ticket"]) = false := by
  constructor <;> decide +kernel

#print axioms namedSpineSurvives
#print axioms closesWithScopedPremise
#print axioms refusesBodyWithoutGuard
#print axioms argumentSortsDistinguishScopes
