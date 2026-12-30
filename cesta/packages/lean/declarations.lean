import Lean

/-!
Prints C declarations of the functions that modules export to C or expect from
it, with the ownership that compiled Lean code gives each argument:

    lean --run declarations.lean MODULE...

A module stands for itself and all modules below it. A type of `lean.h` such as
`lean_obj_arg` says that the function consumes the argument, `b_lean_obj_arg`
that it only borrows it. Of a result Lean's compiler often knows that it is
certainly a counted object (`lean_object_res`), as that of every `IO` function,
or never one (`lean_tagged_res`), as that of a `BaseIO` function without an
answer. A parameter that has no value in compiled code is not passed to a
function that C defines; one that Lean defines still receives it.
-/

open Lean IR

/-- The C type of a value, or nothing where C has no name for it. The names for
pointers are those of a value that is certainly an object, of one that never is,
and of one that may be either. -/
def cType (object tagged either : String) : IRType → Option String
  | .uint8 => "uint8_t" | .uint16 => "uint16_t" | .uint32 => "uint32_t" | .uint64 => "uint64_t"
  | .usize => "size_t" | .float => "double" | .float32 => "float"
  | .object => object | .tagged | .erased => tagged | .tobject => either
  | .void | .struct .. | .union .. => none

/-- Functions that only compiled code calls and that lend their result, which the
compiler knows by their names. -/
def lending : List Name := [``Array.getInternalBorrowed, ``Array.get!InternalBorrowed, ``Array.ugetBorrowed]

/-- The declaration of `decl` under the C name `name`. -/
def declaration (name : String) (decl : Decl) (definedInC : Bool) : Option String := do
  let passed := decl.params.filter fun p => !p.ty.isVoid && !(definedInC && p.ty.isErased)
  let types ← passed.toList.mapM fun p =>
    let pointer := if p.borrow then "b_lean_obj_arg" else "lean_obj_arg"
    cType pointer pointer pointer p.ty
  let parameters := if types.isEmpty then "void" else ", ".intercalate types
  let result ← if lending.contains decl.name then cType "b_lean_obj_res" "b_lean_obj_res" "b_lean_obj_res" decl.resultType
    else cType "lean_object_res" "lean_tagged_res" "lean_obj_res" decl.resultType
  return s!"LEAN_EXPORT {result} {name}({parameters});"

unsafe def main (arguments : List String) : IO UInt32 := do
  if arguments.isEmpty then
    IO.eprintln "usage: lean --run declarations.lean MODULE..."
    return 2
  let modules := arguments.map String.toName
  initSearchPath (← getBuildDir)
  let env ← importModules (modules.toArray.map fun m => { module := m }) {}
  let names := env.constants.fold (fun (all : Array Name) n _ => all.push n) #[]
  let mut lines : Array String := #[]
  for n in names do
    let some i := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[i]? | continue
    unless modules.any (·.isPrefixOf m) do continue
    let some decl := findEnvDecl env n | continue
    if let some name := getExportNameFor? env n then
      if !decl.params.isEmpty then
        if let some line := declaration name.toString decl false then lines := lines.push s!"{line}  /* {n} */"
    if let some data := getExternAttrData? env n then
      if let some (.standard _ name) := getExternEntryFor data `c then
        if let some line := declaration name decl true then lines := lines.push s!"{line}  /* {n} */"
  for line in lines.qsort (· < ·) do IO.println line
  return 0
