import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedReadback
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

open Lean (Json)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation
open PrivateCalls.Queries.Ordered.GuestDepth (readNativeGraph)

#module_tree "ScopedOrderedFrontier.module" as ScopedChoice
#module_tree "ScopedPremiseJoins.module" as PremiseJoins

private def lam (body : Pattern) : Pattern := .apply "Lam" [.lambda none body]
private def pair (left right : Pattern) : Pattern := .apply "Pair" [left,right]

private def branches : Pattern :=
  lam (lam (.apply "Choice" [pair (.bvar 1) (.bvar 0),pair (.bvar 0) (.bvar 1)]))

private def contextual : Pattern :=
  lam (.apply "Use" [lam (pair (.bvar 1) (.bvar 0)),.bvar 0])

private def spin : Pattern := lam (.apply "Choice" [.apply "Spin" [],.bvar 0])

private def joined (head : String) : Pattern :=
  lam (.apply head [.lambda none (.apply "Choice" [pair (.bvar 1) (.bvar 0),pair (.bvar 0) (.bvar 1)])])

private def scopedMatch (index : Nat) : Pattern :=
  lam (.apply "Box" [.lambda none (.apply "Same" [.bvar 1,.bvar index])])

private def tree (index : Nat) : Pattern :=
  (List.range 24).foldl (fun child _ => .apply "Tree" [child]) (.apply "Same" [.bvar 1,.bvar index])

private def boxChoice (head : String) : Pattern :=
  lam (.apply "Box" [.lambda none (.apply head [tree 1])])

private def strictChoice (index : Nat) : Pattern :=
  lam (.apply "StrictBox" [.lambda none (.apply "FirstChoice" [tree index]),
    .lambda none (.apply "Same" [.bvar 1,.bvar 1])])

private def gather (first second : Nat) : Pattern :=
  .apply "Gather" [.apply "Same" [.bvar first,.bvar second]]

private def check (p : EvaluationLocalWords.Program) (mode : String) (start : Pattern)
    (addresses : List (List Nat)) (wire : Json) (refuseSwapped : Bool := false) : Except String Unit := do
  let [_,_,.arr replies,dag] := (← wire.getArr?).toList | throw "invalid native ordered packet"
  unless replies.size == addresses.length do throw "unexpected number of native replies"
  let read ← readNativeGraph dag
  let payload ← replies.toList.mapM fun answer => do
    let [value,history] := (← answer.getArr?).toList | throw "invalid native ordered reply"
    return (← read value, ← read history)
  for (address,value,history) in addresses.zip payload do
    let _ ← PrivateCalls.Queries.Ordered.ScopedReadback.verify p mode start 128 address value history
  if refuseSwapped then
    let (_ :: (value,history) :: _) := payload | throw "missing second occurrence for the swap control"
    match PrivateCalls.Queries.Ordered.ScopedReadback.verify p mode start 128 [0] value history with
    | .error "the scoped receipt differs from the captures of the addressed source path" => pure ()
    | _ => throw "accepted a different proof of the same scoped value at the first address"
    let opened := Pattern.apply "PcOpened" [.apply "0" []]
    let unclosed := Pattern.apply "PcRoot" [.apply "PcProof0" [opened],.apply "PcEnd" []]
    for (badValue,badHistory) in [(opened,history),(value,unclosed)] do
      match PrivateCalls.Queries.Ordered.ScopedReadback.verify p mode start 128 [0] badValue badHistory with
      | .error "opened name lies outside the outer answer" => pure ()
      | _ => throw "accepted an opened name in a public value or receipt"

private def controls (packets : Json) : Except String Unit := do
  let mode := "SearchScopes"
  let p ← EvaluationLocalWords.compileLocal ScopedChoice.library ScopedChoice.document mode (some "ScopedChoice")
  let joins ← EvaluationLocalWords.compileLocal PremiseJoins.library PremiseJoins.document "JoinScopes" (some "ScopedCalls")
  let single ← EvaluationLocalWords.compileLocal PremiseJoins.library PremiseJoins.document "SingleScope" (some "SingleCalls")
  let some openRule := joins.presentation.rewrites[4]? | throw "missing scoped open rule"
  let repeated := { openRule with premises := [.congruence openRule.left (.fvar "value")] }
  if EvaluationScopedPremiseDescent.ruleAdmitted repeated then throw "admitted a premise on the whole matched term"
  let compound := Pattern.apply "Same" [.bvar 0,.bvar 0]
  let explicit : RewriteRule := { openRule with
    left := .apply "Box" [.lambda none compound]
    bindings := none
    premises := [.scopedStep ⟨[.base "Term"],.base "Term",compound,.fvar "value"⟩] }
  unless EvaluationScopedPremiseDescent.ruleAdmitted explicit do
    throw "refused a compound request at its authored binder depth"
  let moved := { explicit with premises := [.scopedStep ⟨[],.base "Term",compound,.fvar "value"⟩] }
  if EvaluationScopedPremiseDescent.ruleAdmitted moved then
    throw "admitted a compound request moved outside its binder"
  let dialects ← packets.getArr?
  unless dialects.size == 2 do throw "expected packets from HE and PeTTa"
  for cases in dialects do
    let [ordered,application,pending,premised,hit,miss,triple,fast,reverse,guard,guardMiss,compound,compoundMiss,sole] :=
      (← cases.getArr?).toList | throw "missing scoped packet"
    check p mode branches [[0],[1],[2]] ordered true
    check p mode contextual [[0]] application
    check p mode spin [[2]] pending
    check joins "JoinScopes" (joined "Join") [[0],[1],[2],[3],[4]] premised true
    check joins "JoinScopes" (scopedMatch 1) [[0]] hit
    check joins "JoinScopes" (scopedMatch 0) [[]] miss
    check joins "JoinScopes" (joined "Trio") ((List.range 9).map fun i => [i]) triple
    check joins "JoinScopes" (boxChoice "FirstChoice") [[0],[1]] fast
    check joins "JoinScopes" (boxChoice "LastChoice") [[0],[1]] reverse
    check joins "JoinScopes" (strictChoice 1) [[0]] guard
    check joins "JoinScopes" (strictChoice 0) [[]] guardMiss
    check joins "JoinScopes" (lam (gather 0 0)) [[0]] compound
    check joins "JoinScopes" (lam (lam (gather 1 0))) [[]] compoundMiss
    check single "SingleScope" (.apply "Box" [.lambda none (.apply "Leaf" [])]) [[0]] sole

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: CheckScopedOrderedReplies PACKETS")
  let text ← IO.FS.readFile file
  match (Json.parse text).bind controls with
  | .error reason => throw (IO.userError reason)
  | .ok () => IO.println "Checked 60 addressed native replies and 14 scope, proof and admission refusals"
