module

import Mettapedia.GSLT.Dedukti.PureTypeSystem
meta import Mettapedia.GSLT.Dedukti.PureTypeSystem
import Mettapedia.GSLT.LanguageDef.LF.Profiles
meta import Mettapedia.GSLT.LanguageDef.LF.Profiles

/-! Emit the declarations of an LF profile for the shared dependent inference rules. -/

open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFProfile

private def sortName : Srt → String
  | .type => "Type"
  | .kind => "Kind"

private def axioms (profile : Profile) : List (Srt × Srt) :=
  [Srt.type, .kind].filterMap fun s => (profile.sortAxiom s).map (fun t => (s, t))

theorem axiomMembership (profile : Profile) (s t : Srt) :
    (s, t) ∈ axioms profile ↔ profile.sortAxiom s = some t := by
  cases s <;> simp [axioms, List.mem_filterMap]

private def render (profile : Profile) : String :=
  let sortRules := (axioms profile).map fun (s, t) =>
    s!"(infer Universe-{sortName s} --- (sort-axiom {sortName s} {sortName t}))"
  let productRules := profile.products.zipIdx.map fun (p, i) =>
    s!"(infer Product-{i} --- (product-sort {sortName p.domain} {sortName p.codomain} {sortName p.result}))"
  String.intercalate "\n" (sortRules ++ productRules) ++ "\n"

public def main (args : List String) : IO Unit := do
  match args with
  | ["lf"] => IO.print (render standardLF)
  | ["coc"] => IO.print (render Mettapedia.GSLT.Dedukti.constructions)
  | _ => throw (IO.userError "expected lf or coc")
