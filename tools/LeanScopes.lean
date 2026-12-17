import LeanExport.Basic

/-!
# Export Lean proofs with a shared set of assumptions

Use the same Lean installation and import path as the project. The module
command writes a closed export to stdout. The unit command separates the
dependencies of a single module from its own declarations. The split command
shares dependencies between theorem questions. Check each extension against
the checked common prefix, with a fresh table of syntax indices.

    lean --run tools/LeanScopes.lean module MODULE ...
    lean --run tools/LeanScopes.lean unit DIRECTORY MODULE
    lean --run tools/LeanScopes.lean split DIRECTORY MODULE THEOREM THEOREM ...

The exporter is a development tool. All proof bodies pass through LeanExport.
Neither the module inventory nor the list of visited names is an admission.
-/

open Lean

namespace LeanScopes

private def parseName (spelling : String) : IO Name := do
  let some name := Syntax.decodeNameLit ("`" ++ spelling)
    | throw <| IO.userError s!"invalid Lean name {spelling}"
  return name

private def readEnvironment (modules : Array Name) : IO Environment := do
  importModules (modules.map fun name => { module := name }) {}

private structure Selection where
  names : Array Name := #[]
  included : Nat := 0
  unsafeCount : Nat := 0
  partialCount : Nat := 0
  theorems : Nat := 0

/-- Select by module of origin. Private declarations and those in other
namespaces belong to their defining module too. -/
private def select (env : Environment) (keep : Name → Bool) : IO Selection := do
  let mut s : Selection := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if keep mod.module then
      s := { s with included := s.included + 1 }
      for info in data.constants do
        if info.isUnsafe then
          s := { s with unsafeCount := s.unsafeCount + 1 }
        else if info.isPartial then
          s := { s with partialCount := s.partialCount + 1 }
        else
          if let .thmInfo _ := info then s := { s with theorems := s.theorems + 1 }
          s := { s with names := s.names.push info.name }
  if s.names.isEmpty then throw <| IO.userError "no safe roots in the selected modules"
  IO.eprintln s!"{s.included} modules, {s.names.size} safe roots including {s.theorems} theorems"
  IO.eprintln s!"Root selection excluded {s.unsafeCount} unsafe and {s.partialCount} partial declarations"
  return s

/-- Export the named modules and their loaded submodules. -/
def exportModules (modules : List String) : IO Unit := do
  let roots ← modules.toArray.mapM parseName
  let env ← readEnvironment roots
  let s ← select env fun mod => roots.any (·.isPrefixOf mod)
  LeanExport.dumpEnv env (some s.names.toList)

private def sameNames (xs ys : NameHashSet) : Bool :=
  xs.size == ys.size && xs.toList.all ys.contains

/-- Use the exporter itself to discover dependencies, including implicit
dependencies of literals and all members of a mutual declaration. The
syntax tables are local to the stream. Only declaration names from the
same environment can be shared across calls. -/
private def emit (env : Environment) (out : IO.FS.Stream) (names : List Name)
    (previous : NameHashSet := {}) : IO NameHashSet := do
  IO.withStdout out do
    LeanExport.M.run env do
      LeanExport.initState env
      modify fun s => { s with visitedConstants := previous }
      LeanExport.dumpMetadata
      for name in names do
        modify fun s => { s with noMDataExprs := {} }
        LeanExport.dumpConstant name
      out.flush
      return (← get).visitedConstants

private def output (path : System.FilePath) : IO IO.FS.Stream := do
  return .ofHandle (← IO.FS.Handle.mk path .writeNew)

private def closureOf (env : Environment) (names : List Name) : IO NameHashSet := do
  let quiet : IO.FS.Stream := { (← IO.getStdout) with
    write := fun _ => pure (), putStr := fun _ => pure (), flush := pure () }
  emit env quiet names

private def common (dir : System.FilePath) (env : Environment) (names : List Name) :
    IO NameHashSet := do
  IO.FS.createDir dir
  if names.isEmpty then return {}
  let base ← emit env (← output (dir / "common.ndjson")) (names.mergeSort Name.quickLt)
  unless base.size == names.length && names.all base.contains do
    throw <| IO.userError "common declarations are not closed under dependencies"
  return base

private def finish (dir : System.FilePath) (mod : String) (base : NameHashSet)
    (entries : List (String × Json)) : IO Unit := do
  let manifest := Json.mkObj ([
    ("module", toJson mod), ("lean", toJson Lean.githash),
    ("common", if base.isEmpty then Json.null else toJson "common.ndjson"),
    ("constants", toJson base.size)] ++ entries)
  let index ← output (dir / "index.json")
  index.putStrLn manifest.pretty
  index.flush

/-- A module may define a theorem in another module's namespace. The actual
module data determines the boundary. All other names in the export must be
available before the local declarations are checked. -/
def exportUnit (dir : System.FilePath) (mod : String) : IO Unit := do
  let moduleName ← parseName mod
  let env ← readEnvironment #[moduleName]
  let s ← select env (· == moduleName)
  let names := s.names.toList
  let owned := names.foldl (fun (t : NameHashSet) n => t.insert n) {}
  let closure ← closureOf env names
  unless owned.size == names.length && names.all closure.contains do
    throw <| IO.userError "duplicate or missing local declaration"
  let base ← common dir env (closure.toList.filter fun n => !owned.contains n)
  let file := "local.ndjson"
  let result ← emit env (← output (dir / file)) names base
  unless sameNames result closure do
    throw <| IO.userError s!"dependency mismatch for {mod}"
  finish dir mod base [("local", toJson file), ("owned", toJson owned.size),
    ("theorems", toJson s.theorems), ("unsafeRootsExcluded", toJson s.unsafeCount),
    ("partialRootsExcluded", toJson s.partialCount)]

def split (dir : System.FilePath) (mod : String) (questions : List String) : IO Unit := do
  let names ← questions.mapM parseName
  if names.length < 2 || names.eraseDups.length != names.length then
    throw <| IO.userError "supply at least two distinct theorem names"
  let env ← readEnvironment #[← parseName mod]
  let mut closures := #[]
  for name in names do
    let some (.thmInfo _) := env.find? name
      | throw <| IO.userError s!"expected an available theorem {name}"
    closures := closures.push (← closureOf env [name])
  -- Keep a requested theorem in its own extension even when another
  -- question cites it. Each extension must end in the requested theorem.
  let some first := closures[0]? | throw <| IO.userError "empty question set"
  let shared := first.toList.filter fun n =>
    !names.contains n && closures.all (·.contains n)
  let base ← common dir env shared
  let mut branches := #[]
  for name in names, closure in closures, i in [1:names.length + 1] do
    let file := s!"branch-{i}.ndjson"
    let result ← emit env (← output (dir / file)) [name] base
    unless sameNames result closure do
      throw <| IO.userError s!"dependency mismatch for {name}"
    branches := branches.push <| Json.mkObj [
      ("root", toJson name.toString), ("file", toJson file),
      ("constants", toJson (result.size - base.size))]
  finish dir mod base [("branches", Json.arr branches)]

end LeanScopes

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | "module" :: name :: rest => LeanScopes.exportModules (name :: rest)
  | ["unit", dir, mod] => LeanScopes.exportUnit dir mod
  | "split" :: dir :: mod :: names => LeanScopes.split dir mod names
  | _ => throw <| IO.userError "expected module MODULE ..., unit DIRECTORY MODULE or split DIRECTORY MODULE ROOT ROOT ..."
