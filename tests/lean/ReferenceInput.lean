import Lean.Data.Json
import TCalcSpec.LeanKernel.Checker

/-! Read a checker input with the standalone Lean decoder. An inductive block
is one submitted declaration and its first inductive type is the published root. -/

open TCalcSpec.LeanKernel

private def lead : KDecl → Option (KName × ExprId × Option ExprId)
  | .axiomDecl v => some (v.name, v.type, none)
  | .defDecl v => some (v.name, v.type, some v.value)
  | .thmDecl v => some (v.name, v.type, some v.value)
  | .opaqueDecl v => some (v.name, v.type, some v.value)
  | .quotDecl v => some (v.name, v.type, none)
  | .inductiveDecl b => b.types.head?.map fun v => (v.name, v.type, none)

private def hex64 (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

private def inputReceipt (file : String) : IO Unit := do
  match NDJSON.decodeBytes (← IO.FS.readBinFile file) with
  | .accepted (arena, decls, _, sha) =>
    let root := decls.back?.bind lead
    let hash := fun e => hex64 (Checker.hashExpr arena e)
    let fields := [("input_sha256", Lean.toJson sha), ("decl_count", Lean.toJson decls.size),
      ("root", Lean.toJson (root.map fun (n, _, _) => toString n)),
      ("root_type_hash", Lean.toJson (root.map fun (_, ty, _) => hash ty)),
      ("root_proof_hash", Lean.toJson (root.bind fun (_, _, v) => v.map hash))]
    IO.println (Lean.Json.mkObj fields).compress
  | .rejected reason | .declined reason | .fault reason => throw (IO.userError reason)

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected a Lean NDJSON input")
  args.forM inputReceipt
