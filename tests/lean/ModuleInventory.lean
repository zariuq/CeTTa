import Lean

/-! Emit the safe declarations owned by each module in a modular checker batch.
Run with the matching Lean toolchain, a frozen olean root and the exporter's
newline-separated module list. Each output line describes one module. -/

open Lean

private def nameParts (name : Name) : List Json :=
  let rec visit (n : Name) (suffix : List Json) : List Json :=
    match n with
    | .anonymous => suffix
    | .str p s => visit p (toJson s :: suffix)
    | .num p i => visit p (toJson i :: suffix)
  visit name []

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def ownedRows (data : ModuleData) : Array Json := Id.run do
  let mut result := #[]
  for info in data.constants do
    if !info.isUnsafe && !info.isPartial then
      result := result.push (.arr #[toJson (declarationKind info), .arr (nameParts info.name).toArray])
  return result

def main (args : List String) : IO Unit := do
  let [directory, listing] := args | throw (IO.userError "expected an olean root and a module list")
  let out ← IO.getStdout
  for line in (← IO.FS.readFile listing).splitOn "\n" do
    let modName := line.trimAscii.toString
    if modName.isEmpty then continue
    let some m := Syntax.decodeNameLit ("`" ++ modName) | throw (IO.userError s!"invalid module {modName}")
    let file := modToFilePath (System.FilePath.mk directory) m "olean"
    let (exported, _) ← readModuleData file
    -- The modular exporter imports at private level. An exported interface can
    -- represent an implementation as an axiom until its private part is loaded.
    let (data, view) ← if exported.isModule then do
        let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
          OLeanLevel.private.adjustFileName file]
        let some (last, _) := parts.back? | throw (IO.userError s!"no private module data for {modName}")
        pure (last, "private")
      else pure (exported, "exported")
    let rows := ownedRows data
    out.putStrLn <| (Json.mkObj [("module", toJson modName), ("view", toJson view),
      ("count", toJson rows.size), ("rows", Json.arr rows)]).compress
