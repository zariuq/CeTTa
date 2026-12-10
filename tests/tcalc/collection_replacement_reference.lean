module

import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.LanguageDef.ModuleSource.BinaryCollectionInterpretation
import Mettapedia.OSLF.MeTTaIL.GeneralTypedSitesGenerator

/-! The authored collection law can erase a selected path from the normal form. -/

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource Loader BinaryCollectionInterpretation
open Mettapedia.OSLF.MeTTaIL Syntax GeneralTypedSites

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

#module_tree "collection_replacement.module" as Specimen

private def resolved : Except Error LanguageDef := do
  let (n, v) ← applyTheory Specimen.library Specimen.«module» ["Binary"] []
  return flatten n v

private def binary : LanguageDef := resolved.toOption.get (by decide +kernel)
private def proc : TypeExpr := .base "Proc"
private def empty : Pattern := .apply "Empty" []
private def request : Pattern := .apply "Request" [.bvar 0]
private def reply : Pattern := .apply "Reply" [.bvar 0]
private def box (body : Pattern) := Pattern.apply "Box" [.lambda none body]
private def pair (left right : Pattern) := Pattern.apply "P" [left, right]
private def written := box (pair (pair request empty) request)
private def reassociated := box (pair request (pair empty request))
private def bagImage (term : Pattern) := BagNormalForm.normalForm (some "Empty") (projectBinary "P" term)

private def finds (pattern : Pattern) (address : List Nat) (focus : Pattern) : Bool :=
  (generate binary WellSorted.FreeTypeContext.empty OperationalPermissions.all [] proc pattern).any
    fun site => site.address == address && site.focus == focus && site.focusBound == [proc]

theorem writtenSiteHasTheBoundArgument : finds written [0, 0, 0, 0] request = true := by
  decide +kernel

theorem normalizationErasesGrouping :
    bagImage written = bagImage reassociated ∧
    finds reassociated [0, 0, 0, 0] (.bvar 0) = true ∧
    finds reassociated [0, 0, 0, 0] request = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  exact projectBinary_normalForm_fill "P" "Empty" (.apply "Box" [] (.lambda none .hole) [])
    (projectBinary_associativity "P" "Empty" request empty request)

theorem localRewriteInAuthoredTheory :
    ContextualStep.StepAt (ContextualStep.engineBasePremises Engine.RelationEnv.empty)
      binary 1 request reply := by
  apply ContextualStep.mem_rewriteAt_iff_stepAt.mp
  decide +kernel

#print axioms writtenSiteHasTheBoundArgument
#print axioms normalizationErasesGrouping
#print axioms localRewriteInAuthoredTheory
