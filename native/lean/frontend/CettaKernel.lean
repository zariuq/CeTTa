import Lean
import Lean.Shell
import Std
import LeanExport.Basic

/-!
CeTTa's Lean kernel in the place of Lean's own. Lean's front end asks it for every declaration that it wants to
add. Nothing here is trusted: what is written wrongly is refused by the kernel that reads it.

The elaborator tries things out. So a name of the file can have another meaning on another branch of its work.
Each meaning gets a name of its own for the kernel, and the kernel never has to forget one. From the library the
kernel gets the definitions themselves, also where a `module` sees only their types.
-/

open Lean

namespace CettaKernel

@[extern "lean_elab_add_decl_without_checking"]
private opaque addUnchecked (env : Environment) (decl : @& Declaration) : Except Kernel.Exception Environment

@[extern "lean_elab_add_decl_stock"]
private opaque addOfficial (env : Environment) (beats depth : USize) (decl : @& Declaration)
    (cancel : @& Option IO.CancelToken) : Except Kernel.Exception Environment

@[extern "lean_environment_add"]
private opaque insert (env : Kernel.Environment) (info : ConstantInfo) : Kernel.Environment

/-- A declaration as the kernel reads it (`objects.c`): all fields are objects, in this order. -/
structure Declared where
  /-- Definition, theorem, opaque definition, axiom, family, constructor, recursor, part of the quotients. -/
  kind         : Nat
  name         : Name
  params       : List Name
  type         : Expr
  value        : Option Expr := none
  /-- What was declared together, or the family of a constructor. -/
  members      : List Name := []
  constructors : List Name := []
  rules        : List RecursorRule := []
  numbers      : Array Nat := #[]
  /-- One if the kernel looks whether it is on record. A theorem comes without its proof then. -/
  recorded     : Nat := 0

/-- Since 4.38 an inductive type says what its values may be used for. Before that it said whether it is reflexive. -/
private def marks (v : InductiveVal) : Array Nat := by first
  | exact #[v.isReflexive.toNat]
  | exact #[0, v.isImpredicative.toNat + 2 * v.isK.toNat + 4 * v.hasProjections.toNat + 8 * v.hasEta.toNat + 16 * v.hasLargeElim.toNat]

private def declared (info : ConstantInfo) : Declared :=
  let make (kind : Nat) : Declared := { kind, name := info.name, params := info.levelParams, type := info.type }
  match info with
  | .defnInfo v => { make 0 with value := v.value, members := v.all, numbers := match v.hints with
      | .opaque => #[0, 0]
      | .abbrev => #[1, 0]
      | .regular height => #[2, height.toNat] }
  | .thmInfo v => { make 1 with value := v.value, members := v.all }
  | .opaqueInfo v => { make 2 with value := v.value, members := v.all }
  | .axiomInfo _ => make 3
  | .inductInfo v => { make 4 with members := v.all, constructors := v.ctors
                                   numbers := #[v.numParams, v.numIndices, v.numNested, v.isRec.toNat] ++ marks v }
  | .ctorInfo v => { make 5 with members := [v.induct], numbers := #[v.numParams, v.cidx, v.numFields] }
  | .recInfo v => { make 6 with members := v.all, rules := v.rules
                                numbers := #[v.numParams, v.numIndices, v.numMotives, v.numMinors, v.k.toNat] }
  | .quotInfo v => { make 7 with numbers := #[match v.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3] }

private def recorded (info : ConstantInfo) : Declared :=
  let whole := declared info
  { whole with value := if info matches .defnInfo _ then whole.value else none, recorded := 1 }

/-- How many blocks were accepted, how many of them were on record, and the verdict on the next one if there is one.
There are two kernels: the QUICK one relies on the record. TURN makes two questions different. -/
@[extern "cetta_kernel_judge"]
private opaque judgeBlocks (quick : Bool) (blocks : @& Array (Array Declared)) (turn : UInt64) : String

/-- Wait until the kernel is free. The answer is false if nobody wants to know any more. -/
@[extern "cetta_kernel_enter"]
private opaque enterKernel (cancel : @& Option IO.CancelToken) : BaseIO Bool
@[extern "cetta_kernel_leave"]
private opaque leaveKernel : BaseIO Unit
@[export cetta_kernel_is_cancelled]
def isCancelled (token : IO.CancelToken) : BaseIO Bool := token.isSet
/-- The next question goes to a kernel that knows nothing yet. -/
@[extern "cetta_kernel_forget"]
private opaque forget (quick : Bool) : BaseIO Unit

/-- The record of what was accepted before (`facts.c`), in this file. -/
@[extern "cetta_record_open"]
private opaque openRecord (path : @& String) : BaseIO Bool
/-- Another kernel does not rely on what this one has checked. -/
@[extern "cetta_kernel_version"]
private opaque version : Unit → String

/-- What differs between the blocks and the same declarations as text, or nothing. -/
@[extern "cetta_kernel_compare"]
private opaque compareForms (blocks : @& Array (Array Declared)) (text : @& String) (turn : UInt64) : String

/-- What has happened so far. -/
structure Counts where
  asked     : Nat := 0
  refused   : Nat := 0
  undecided : Nat := 0
  official  : Nat := 0
  /-- Where the two kernels disagree, if both were asked. -/
  onlyOther : Nat := 0
  onlyStock : Nat := 0
  /-- Where Lean's own kernel reached one of its limits. That is no refusal. -/
  gaveUp    : Nat := 0
  /-- What could not even be formed: a family with a constructor that is none, for example. It was not added. -/
  malformed : Nat := 0
  deriving Inhabited

/-- A module that was opened for its private parts. -/
structure Module where
  constants : Std.HashMap Name ConstantInfo
  imports   : Array Import

/-- A constant that is used somewhere: one of the library, which stands in this module, or one of the file. -/
structure Use where
  name    : Name
  module? : Option Name

/-- Constants that can only be added together, and what has to be there before. -/
structure Block extends Use where
  members  : List ConstantInfo
  uses     : List Use
  /-- Should it be on record? Then the kernel gets only the statement of a theorem. -/
  isRecalled : Bool := false

/-- What a block of the file means. The constants alone do not say it: on another branch of the elaborator's work the
very same definition can use a name for something else. -/
structure Meaning where
  members : List ConstantInfo
  /-- The names that the kernel has for them. -/
  names   : List Name
  /-- All constants that they mention, and those of the file among them with the kernel's names for these. If they were
  only looked up on the record, these are the constants of the statement. -/
  uses    : List Use
  below   : List (Name × Name)
  isRecalled : Bool

/-- The names that the kernel has for constants of an environment. It is known by its map of the file's constants,
which is held here, so that no other one can come to stand at its address. -/
structure Branch where
  constants : PersistentHashMap Name ConstantInfo
  names     : PersistentHashMap Name Name

structure Session where
  /-- Does its kernel rely on the record? -/
  quick     : Bool
  /-- Has another kernel seen the beginning of the file? -/
  isLater   : Bool := false
  /-- Says from which module a constant comes. -/
  file      : Environment
  /-- The same for the kernel. It holds the definitions of the library if the file is no `module`. -/
  imported  : Kernel.Environment
  modules   : Std.HashMap Name Module := {}
  /-- The modules whose public parts the file sees. -/
  visible   : NameHashSet := {}
  /-- Which of them a module of the library sees, as bits, with its private imports or without. -/
  views     : Std.HashMap (Name × Bool) Nat := {}
  /-- For a name all modules among them that have a constant of this name. -/
  holders   : Std.HashMap Name (List Nat) := {}
  /-- What the kernel has got, or gets next, under the names that it has there. -/
  env       : Kernel.Environment
  /-- All of these names. A constant that comes later and has one of them gets another one. -/
  taken     : NameHashSet := {}
  /-- The names of the constants of the library among them. Two modules can have constants of one name. -/
  library   : Std.HashMap (Name × Name) Name := {}
  /-- The meanings that a name of the file has had so far. -/
  meanings  : Std.HashMap Name (List Meaning) := {}
  /-- The names of the file as far as they are settled in the environment at hand, and in those before. -/
  names     : PersistentHashMap Name Name := {}
  branches  : Std.HashMap USize Branch := {}
  accepted  : NameHashSet := {}
  failed    : Std.HashMap Name String := {}
  /-- Theorems of the library that are not on record, with their modules. -/
  unknown   : Std.HashSet (Name × Name) := {}
  /-- So many blocks are handed over at once. If all of them are accepted, it can be more the next time. -/
  batch     : Nat
  documents : UInt64 := 0
  renamed   : Nat := 0
  /-- Constants of the file that the kernel has got, and whose names mean something else by now. -/
  outdated  : Nat := 0
  /-- Definitions and theorems of the library that were checked, and those that were on record. -/
  checked   : Nat := 0
  recalled  : Nat := 0

/-- The two sessions: the one that checks everything, and the quick one. -/
initialize whole : IO.Ref (Option Session) ← IO.mkRef none
initialize quick : IO.Ref (Option Session) ← IO.mkRef none
initialize counts : IO.Ref Counts ← IO.mkRef {}

/-- The files of the imported modules, if the caller has resolved them already (`lean --setup`). -/
initialize artifacts : IO.Ref (NameMap ImportArtifacts) ← IO.mkRef {}

@[export cetta_kernel_setup]
def readSetup (path : String) : IO Unit := do artifacts.set (← ModuleSetup.load path).importArts

/-- Where the declarations are written as well, for a reader outside. -/
initialize folder? : Option String ← IO.getEnv "CETTA_KERNEL_DOCUMENTS"
/-- Are they compared with their text as well? -/
initialize compares : Bool ← return (← IO.getEnv "CETTA_KERNEL_COMPARE").isSome

/-- Is there a record? It stands beside this program, or where the user says. An empty name means that there is none. -/
initialize hasRecord : Bool ← do
  if folder?.isSome || compares then return false
  let folder ← match ← IO.getEnv "CETTA_KERNEL_RECORD" with
    | some folder => pure folder
    | none => pure s!"{(← IO.appDir).parent.getD "."}/checked"
  if folder.isEmpty then return false
  try IO.FS.createDirAll folder catch _ => pure ()
  openRecord s!"{folder}/{version ()}"

/-- `_private.Some.Module.0.name` belongs to `Some.Module`. -/
private def privateModule? : Name → Option Name
  | .str p _ => privateModule? p
  | .num p 0 => if isHeader p then some (p.replacePrefix `_private .anonymous) else privateModule? p
  | .num p _ => privateModule? p
  | .anonymous => none
where
  isHeader : Name → Bool
    | .str .anonymous "_private" => true
    | .str p _ => isHeader p
    | _ => false

/-- Lake can keep the object files of a module in its cache. Then only a trace stands where Lean looks for them, with the
names that they have there. The folder is the one of the files that Lake has named, or Lake tells it to an editor. -/
private def cachedFiles (main : System.FilePath) : IO (Array System.FilePath) := do
  let named := (← artifacts.get).toList.filterMap fun (_, a) => a.olean?.bind (·.parent)
  let some folder := named.find? (·.fileName == some "artifacts") <|>
    (← IO.getEnv "LAKE_CACHE_DIR").map fun cache => System.FilePath.mk cache / "artifacts" | return #[]
  let trace := main.withExtension "trace"
  unless ← trace.pathExists do return #[]
  let text ← IO.FS.readFile trace
  let names : Except String (Array String) := do (← (← Json.parse text).getObjVal? "outputs").getObjValAs? (Array String) "o"
  (names.toOption.getD #[]).map (fun (name : String) => folder / name) |>.filterM (·.pathExists)

/-- The files of an imported module. A build tool names only the public one if the file may not see more. The others
stand beside it, or where Lean looks for modules. -/
private def moduleFiles (m : Name) : IO (Array System.FilePath) := do
  let beside (main : System.FilePath) :=
    #[main, OLeanLevel.adjustFileName main .server, OLeanLevel.adjustFileName main .private].filterM (·.pathExists)
  let inPlace := do
    let main ← findOLean m
    let files ← beside main
    if files.isEmpty then cachedFiles main else return files
  let some a := (← artifacts.get).find? m | inPlace
  if a.oleanPrivate?.isSome then return a.oleanParts (inServer := true)
  if let some main := a.olean? then
    let files ← beside main
    if files.size == 3 then return files
  try inPlace catch _ => return a.oleanParts (inServer := true)

/-- An imported module with its private parts. -/
private def openModule (m : Name) : StateRefT Session IO Module := do
  if let some found := (← get).modules[m]? then return found
  let files ← moduleFiles m
  let some (data, _) := (← readModuleDataParts files).back? | throw (IO.userError s!"no object file of {m}")
  -- In the other parts a theorem has no proof, and a definition need not have its value.
  if data.isModule && files.size < 3 then throw (IO.userError s!"the private part of {m} is missing")
  let mut constants := Std.HashMap.emptyWithCapacity data.constNames.size
  for n in data.constNames, info in data.constants do constants := constants.insert n info
  let found := { constants, imports := data.imports }
  modify fun s => { s with modules := s.modules.insert m found }
  return found

/-- The modules that M sees, among those that the file sees, as bits. A module sees what it imports, and what is
imported there with `public`. After `import all` it sees the private imports as well. -/
private partial def view (m : Name) (whole : Bool) : StateRefT Session IO Nat := do
  if let some bits := (← get).views[(m, whole)]? then return bits
  let index? := (← get).file.getModuleIdx? m
  -- What the file has loaded of a module names the public imports only.
  let imports ← match index?.bind ((← get).file.header.moduleData[·]?) with
    | some data => if whole then pure (← openModule m).imports else pure data.imports
    | none => pure (← openModule m).imports
  let mut bits := match index? with
    | some i => 1 <<< i.toNat
    | none => 0
  for i in imports do
    if whole || i.isExported then bits := bits ||| (← view i.module (whole && i.importAll))
  modify fun s => { s with views := s.views.insert (m, whole) bits }
  return bits

/-- The modules that the file has loaded and that have a constant N. There can be several: Lean makes some theorems in
each module that asks for them. -/
private def holdersOf (n : Name) : StateRefT Session IO (List Nat) := do
  if let some found := (← get).holders[n]? then return found
  let data := (← get).file.header.moduleData
  let found := (List.range data.size).filter fun i => data[i]?.any (·.constNames.contains n)
  modify fun s => { s with holders := s.holders.insert n found }
  return found

/-- The constant of the library that is called N in a module of the library, or in the file itself, with its definition
and its module. Nothing is found if N belongs to the file. A file that is no `module` sees everything. A `module` sees
many definitions only by their types, and some constants not at all. Then the module that they stand in is opened. -/
private def library? (n : Name) (user? : Option Name) : StateRefT Session IO (Option (ConstantInfo × Name)) := do
  let file := (← get).file
  let index? := file.getModuleIdxFor? n
  let seen? := index?.bind (file.header.moduleNames[·]?)
  if !file.header.isModule then
    let imported := (← get).imported
    return seen?.bind fun m => (imported.find? n).map (·, m)
  if let some user := user? then if let some info := (← openModule user).constants[n]? then return some (info, user)
  if let some i := index? then
    let m? ← match user? with
      | none => pure seen?
      | some user => do
        let bits ← view user true
        if bits.testBit i.toNat then pure seen? else
        pure <| ((← holdersOf n).find? bits.testBit).bind (file.header.moduleNames[·]?)
    if let some m := m? then return ((← openModule m).constants[n]?).map (·, m)
  -- The file does not see this one. So it stands in a module that the user sees and the file does not, or in a private
  -- part. The name of a private constant is no guide: Lean makes some of them in the module that asks for them.
  let mut rest := match user? with
    | some user => #[(user, true)]
    | none => ((privateModule? n).filter (· != file.mainModule)).toArray.map (·, true)
  let visible := (← get).visible
  let mut seen : NameMap Bool := {}
  let mut next := 0
  repeat
    let some (m, whole) := rest[next]? | break
    next := next + 1
    if (seen.find? m).any (· || !whole) then continue
    seen := seen.insert m whole
    let found ← openModule m
    if let some info := found.constants[n]? then return some (info, m)
    for i in found.imports do
      if (whole || i.isExported) && (i.importAll || !visible.contains i.module) then
        rest := rest.push (i.module, whole && i.importAll)
  return none

private def recursorNames (find? : Name → Option ConstantInfo) (family : InductiveVal) : List Name :=
  let first := family.all.headD family.name
  (family.all.map (·.str "rec") ++ (List.range family.numNested).map fun i => first.str s!"rec_{i+1}").filter
    fun n => (find? n).isSome

/-- The constants that can only be added together with N. -/
private def together (find? : Name → Option ConstantInfo) (n : Name) : List ConstantInfo :=
  let ofFamily (family : Name) : List ConstantInfo := match find? family with
    | some (.inductInfo v) =>
      let families := v.all.filterMap find?
      let constructors := families.flatMap fun info => match info with
        | .inductInfo w => w.ctors.filterMap find?
        | _ => []
      families ++ constructors ++ (recursorNames find? v).filterMap find?
    | _ => []
  match find? n with
  | some (.inductInfo v) => ofFamily v.name
  | some (.ctorInfo v) => ofFamily v.induct
  | some (.recInfo v) => ofFamily (v.all.headD n)
  | some (.quotInfo _) => [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind].filterMap find?
  | some info => [info]
  | none => []

private def terms : ConstantInfo → List Expr
  | .recInfo v => v.type :: v.rules.map (·.rhs)
  | info => info.type :: (info.value? (allowOpaque := true)).toList

/-- The constants that some terms mention, each one once, and if there are numbers and strings in them. -/
structure Mentioned where
  names  : Array Name
  number : Bool
  string : Bool
  deriving Inhabited

@[extern "cetta_mentioned"]
private opaque mentioned (terms : @& List Expr) : Mentioned

/-- What a block uses, each constant with its module. Of a theorem on record that is what its statement uses. -/
private def usesOf (env : Kernel.Environment) (user? : Option Name) (members : List ConstantInfo) (isRecalled : Bool) :
    StateRefT Session IO (List Use) := do
  let own := members.map (·.name)
  let terms := members.flatMap fun info => if isRecalled && !(info matches .defnInfo _) then [info.type] else terms info
  let found := mentioned terms
  let mut uses := []
  for n in found.names do
    if own.contains n then continue
    match ← library? n user? with
    | some (_, m) => uses := { name := n, module? := some m } :: uses
    | none =>
      if let some user := user? then throw (IO.userError s!"{user} uses {n}, and no module that it sees has it")
      uses := { name := n, module? := none } :: uses
  -- The kernel knows these by their names. A module can write a literal and not see them.
  let implied := (if members.any (· matches .quotInfo _) then [``Eq] else []) ++ (if found.number then [``Nat] else []) ++
    if found.string then [``Char.ofNat, ``String.ofList] else []
  for n in implied do
    if own.contains n || uses.any (·.name == n) then continue
    match (← library? n user?) <|> (← library? n none) with
    | some (_, m) => uses := { name := n, module? := some m } :: uses
    | none => if user?.isNone && (env.find? n).isSome then uses := { name := n, module? := none } :: uses
  return uses

private partial def renameTerm (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => let m := f n; if m == n then none else some (.const m us)
    | .proj n i b => let m := f n; if m == n then none else some (.proj m i (renameTerm f b))
    | _ => none

private def rename (f : Name → Name) (info : ConstantInfo) : ConstantInfo :=
  let base (v : ConstantVal) : ConstantVal := { v with name := f v.name, type := renameTerm f v.type }
  match info with
  | .axiomInfo v => .axiomInfo { v with toConstantVal := base v.toConstantVal }
  | .defnInfo v => .defnInfo { v with toConstantVal := base v.toConstantVal, value := renameTerm f v.value, all := v.all.map f }
  | .thmInfo v => .thmInfo { v with toConstantVal := base v.toConstantVal, value := renameTerm f v.value, all := v.all.map f }
  | .opaqueInfo v => .opaqueInfo { v with toConstantVal := base v.toConstantVal, value := renameTerm f v.value, all := v.all.map f }
  | .quotInfo v => .quotInfo v
  | .inductInfo v => .inductInfo { v with toConstantVal := base v.toConstantVal, all := v.all.map f, ctors := v.ctors.map f }
  | .ctorInfo v => .ctorInfo { v with toConstantVal := base v.toConstantVal, induct := f v.induct }
  | .recInfo v => .recInfo { v with toConstantVal := base v.toConstantVal, all := v.all.map f
                                    rules := v.rules.map fun r => { r with ctor := f r.ctor, rhs := renameTerm f r.rhs } }

/-- Names for the constants of a block that nobody has yet: their own, if this is so for them. For a while the
elaborator can have an axiom in the place of a function that it works on. So an axiom of the file does not get the name
itself: the kernel knows `Nat.pow` and others by their names, and computes with them. -/
private def freeNames (members : List ConstantInfo) (ofLibrary : Bool) : StateM Session (List Name) := do
  let s ← get
  let own := members.map (·.name)
  let mut (names, number) := (own, s.renamed)
  if names.any s.taken.contains || (!ofLibrary && members.any (· matches .axiomInfo _)) then
    repeat
      names := own.map (·.replacePrefix .anonymous ((Name.anonymous.str "_branch").num number))
      number := number + 1
      if !names.any s.taken.contains then break
  set { s with renamed := number, taken := names.foldl (·.insert ·) s.taken }
  return names

/-- The name that the kernel has for a constant, if it has one already. -/
private def Session.nameOf? (s : Session) (u : Use) : Option Name :=
  match u.module? with
  | some m => s.library[(m, u.name)]?
  | none => s.names.find? u.name

/-- The kernel computes with these, and it knows them by their names. So for one kernel each of them means one thing. -/
private def known : NameSet := .ofList <| [``Nat, ``Nat.zero, ``Nat.succ, ``Bool, ``Bool.true, ``Bool.false, ``Eq, ``Quot, ``Quot.mk,
  ``Quot.lift, ``Quot.ind, ``List, ``List.nil, ``List.cons, ``Char, ``Char.ofNat, ``String, ``String.ofList, ``UInt8, ``UInt8.ofNat,
  ``ByteArray, ``ByteArray.size, ``Array.mk, ``Iff, ``Nonempty, ``Decidable, ``dite, ``LE.le, ``LT.lt, ``WellFounded.Nat.fix,
  ``outParam, ``semiOutParam, ``optParam, ``autoParam] ++
  ["pred", "add", "sub", "mul", "pow", "shiftLeft", "beq", "ble", "div", "mod", "shiftRight", "land", "lor", "xor", "log2", "gcd",
    "modCore", "decEq", "decLe", "bitwise"].map (``Nat).str

/-- Give the constants of a block their names for the kernel, in the environment at hand. All that it uses has its name
there already. This fails if the kernel knows one of the names, and for it the name means something else. -/
private unsafe def enter (b : Block) : StateM Session Bool := do
  if let some m := b.module? then
    if ((← get).nameOf? b.toUse).isSome then return true
    let names ← freeNames b.members true
    modify fun s => { s with library := (b.members.zip names).foldl (fun all (info, name) => all.insert (m, info.name) name) s.library }
    return true
  let names? := (← get).names
  let below := b.uses.filterMap fun u => if u.module?.isSome then none else (names?.find? u.name).map (u.name, ·)
  let first := (b.members.map (·.name)).headD .anonymous
  let before := ((← get).meanings[first]?).getD []
  let names ← match before.find? fun m => m.isRecalled == b.isRecalled && m.below == below && isBlock m.members b.members with
    | some m => pure m.names
    | none => do
      let taken := (← get).taken
      if b.members.any fun info => known.contains info.name && taken.contains info.name && !(info matches .axiomInfo _) then return false
      let names ← freeNames b.members false
      let more := if before.isEmpty then 0 else names.length
      modify fun s => { s with
        outdated := s.outdated + more
        meanings := s.meanings.insert first ({ b with names, below } :: before) }
      pure names
  modify fun s => { s with names := (b.members.zip names).foldl (fun all (info, name) => all.insert info.name name) s.names }
  return true
where
  isBlock (a b : List ConstantInfo) : Bool := a.length == b.length && (a.zip b).all fun (x, y) => ptrEq x y

/-- The constants of a block under the names that the kernel has for them and for what they use. -/
private def named (s : Session) (b : Block) : List ConstantInfo :=
  if s.renamed == 0 then b.members else
  let names := (b.members.map fun info => { name := info.name, module? := b.module? : Use }) ++ b.uses
  let others := names.filterMap fun u => match s.nameOf? u with
    | some name => if name == u.name then none else some (u.name, name)
    | none => none
  if others.isEmpty then b.members else
  let others : NameMap Name := others.foldl (fun all (n, name) => all.insert n name) {}
  b.members.map (rename fun n => (others.find? n).getD n)

set_option linter.unusedVariables false in
/-- Since 4.38 Lean's exporter collects its text in OUT. Before that it printed all of it. -/
private def exporter (env : Environment) (out : IO.Ref ByteArray) : LeanExport.Context := by first
  | exact { env, out }
  | exact { env }

/-- The constants NAMES of the kernel's environment as an export, for a reader outside. What they rest on was accepted
before, or stands before them. -/
private def write (s : Session) (names : Array Name) : IO String := do
  let mut recursors : NameMap NameSet := {}
  for n in names do
    for info in together s.env.find? n do
      if let .inductInfo v := info then recursors := recursors.insert v.name (NameSet.ofList (recursorNames s.env.find? v))
  let go : LeanExport.M Unit := do
    LeanExport.dumpMetadata
    for n in names do LeanExport.dumpConstant n
  let start : LeanExport.State := { visitedConstants := s.accepted, recursorMap := recursors, noMDataExprs := {}, ignoreMissing := true
                                    visitedNames := ({} : Std.HashMap Name Nat).insert .anonymous 0
                                    visitedLevels := ({} : Std.HashMap Level Nat).insert .zero 0, visitedExprs := {} }
  let out ← IO.mkRef ByteArray.empty
  let (printed, _) ← IO.FS.withIsolatedStreams (isolateStderr := false) <|
    StateT.run (ReaderT.run go (exporter (Environment.ofKernelEnv s.env) out)) start
  return printed ++ String.fromUTF8! (← out.get)

/-- What the kernel says about some blocks. -/
inductive Answer where
  | accepted
  /-- The block with this number is a theorem that is not on record. Those before it are accepted. -/
  | unknown (number : Nat)
  | failed (b : Block) (why : String)
  /-- The answer is not wanted any more. -/
  | interrupted

private unsafe def handOver (blocks : Array Block) : StateRefT Session IO Answer := do
  let s ← get
  let isFact (b : Block) : Bool := b.members matches [.thmInfo _] | [.defnInfo _] | [.opaqueInfo _]
  let infos := blocks.map fun b => (b, named s b)
  let forms := infos.flatMap fun (b, infos) =>
    let infos := infos.toArray
    if b.isRecalled then #[infos.map recorded] else
    -- Each part of the quotients has a record of its own.
    if infos.all (· matches .quotInfo _) then infos.map (#[declared ·]) else #[infos.map declared]
  let env := (infos.toList.flatMap (·.2)).foldl insert s.env
  set { s with env, documents := s.documents + 1 }
  if folder?.isSome || compares then
    let text ← write (← get) (infos.map fun (_, infos) => (infos.map (·.name)).headD .anonymous)
    if let some folder := folder? then IO.FS.writeFile s!"{folder}/{s.documents}.ndjson" text
    let difference := if compares then compareForms forms text s.documents else ""
    if !difference.isEmpty then throw (IO.userError s!"the text of the declarations differs in {difference}")
  let first :: second :: verdict := (judgeBlocks s.quick forms s.documents).splitOn " "
    | throw (IO.userError "no answer")
  let (count, recalled) := (first.toNat?.getD 0, second.toNat?.getD 0)
  let why := " ".intercalate verdict
  let done := infos.extract 0 count
  modify fun s => { s with
    accepted := done.foldl (fun all (_, infos) => infos.foldl (·.insert ·.name) all) s.accepted
    recalled := s.recalled + recalled
    checked := s.checked + (done.countP fun (b, _) => isFact b && (b.module?.isSome || b.isRecalled)) - recalled
    batch := if why.isEmpty then 2 * s.batch else 1 }
  if why.isEmpty then return .accepted
  if why == "interrupted" then return .interrupted
  let some (b, infos) := infos[count]? | throw (IO.userError why)
  if why == "not on record" then
    modify fun s => { s with unknown := s.unknown.insert (b.module?.getD .anonymous, b.name) }
    -- The kernel has not got it. With its proof it is another block, and in the file its name is free for that one.
    if b.module?.isNone then modify fun s => { s with
      taken := infos.foldl (·.erase ·.name) s.taken
      names := s.names.erase b.name
      meanings := s.meanings.insert b.name (((s.meanings[b.name]?).getD []).filter fun m => !(m.isRecalled && enter.isBlock m.members b.members)) }
    return .unknown count
  modify fun s => { s with failed := infos.foldl (·.insert ·.name why) s.failed }
  return .failed b why

/-- What is still to be done: a constant that is needed, and a block once all that it uses is there. -/
inductive Work where
  | need (u : Use)
  | add (b : Block)

/-- What is said if the question is to be asked again, to a new kernel. -/
private def anew := "a name that the kernel knows has two meanings here"

/-- Hand the constant N of ENV to the kernel, and before it all that it rests on. The constants DECLARED are always
checked. What stands below them in the file was accepted before, and a kernel that has not seen it asks the record. -/
private unsafe def admit (env : Kernel.Environment) (declared : List Name) (n : Name) : StateRefT Session IO (Option String) := do
  let said (u : Use) (why : String) : Option String := some (if u.name == n && u.module?.isNone then why else s!"{why}, in {u.name}")
  let mut rest : List Work := [.need { name := n, module? := none }]
  let mut blocks : Array Block := #[]
  let mut ready : NameHashSet := {}
  repeat
    if !blocks.isEmpty && (rest.isEmpty || blocks.size ≥ (← get).batch) then
      match ← handOver blocks with
      | .accepted => pure ()
      | .unknown number =>
        -- Now its proof is needed, and what stands behind it has to wait.
        rest := (blocks.extract number blocks.size).foldr (fun b rest => .need b.toUse :: rest) rest
      | .failed b why => return said b.toUse why
      | .interrupted => return some "interrupted"
      (blocks, ready) := (#[], {})
    let work :: more := rest | break
    rest := more
    match work with
    | .need u =>
      let s ← get
      -- What the kernel has already, or refused.
      if let some name := s.nameOf? u then
        if s.accepted.contains name || ready.contains name then continue
        if let some why := s.failed[name]? then return said u why
      let find? ← match u.module? with
        | some m => if s.file.header.isModule then pure ((← openModule m).constants[·]?) else pure s.imported.find?
        | none => pure env.find?
      let members := together find? u.name
      if members.isEmpty then return some s!"refused: unknown constant '{u.name}'"
      if members.any fun info => info.isUnsafe || info.isPartial then return some s!"was not reached: {u.name} is unsafe"
      let isRecalled := s.quick && (u.module?.isSome || (s.isLater && !declared.contains u.name)) && match members with
        | [.defnInfo _] => true
        | [.thmInfo _] | [.opaqueInfo _] => !s.unknown.contains (u.module?.getD .anonymous, u.name)
        | _ => false
      let before? := if u.module?.isSome then none else
        ((s.meanings[(members.map (·.name)).headD u.name]?).getD []).find? fun m => m.isRecalled == isRecalled && enter.isBlock m.members members
      let uses ← match before? with
        | some m => pure m.uses
        | none => usesOf env u.module? members isRecalled
      rest := uses.map .need ++ .add { u with members, uses, isRecalled } :: rest
    | .add b =>
      unless ← modifyGet fun s => (enter b).run s do return some anew
      let s ← get
      let some name := s.nameOf? b.toUse | throw (IO.userError s!"no name for {b.name}")
      if s.accepted.contains name || ready.contains name then continue
      if let some why := s.failed[name]? then return said b.toUse why
      blocks := blocks.push b
      ready := b.members.foldl (fun all info => match s.nameOf? { b.toUse with name := info.name } with
        | some name => all.insert name
        | none => all) ready
  return none

/-- The verdict on the constants NAMES, which NEW has and OLD has not. Nothing is said if they are accepted. -/
private unsafe def ask (old new : Environment) (names : List Name) : StateRefT Session IO String := do
  let (old, env) := (old.toKernelEnv, new.toKernelEnv)
  let declared := (names.flatMap (together env.find?)).map (·.name)
  if let some n := declared.find? fun n => (old.find? n).isSome then return s!"refused: the constant '{n}' exists already"
  -- What was settled in the old environment holds in the new one, too.
  let address (env : Kernel.Environment) := ptrAddrUnsafe env.constants.map₂
  modify fun s => { s with names := ((s.branches[address old]?).map (·.names)).getD {} }
  let mut answer := ""
  for n in names do
    -- What the kernel has got stays known, also after an error.
    let why? ← try admit env declared n catch e => pure (some s!"was not reached: {e}")
    if let some why := why? then answer := why; break
  modify fun s =>
    let before : Branch := { constants := old.constants.map₂, names := declared.foldl (·.erase ·) s.names }
    let after : Branch := { constants := env.constants.map₂, names := s.names }
    { s with branches := (s.branches.insert (address old) before).insert (address env) after }
  return answer

/-- A session with a kernel that knows nothing yet. What the session BEFORE it found out about the library stays: no
module is read twice. -/
private def newSession (isQuick : Bool) (before? : Option Session) (env : Environment) : IO Session := do
  forget isQuick
  let empty := (← mkEmptyEnvironment).toKernelEnv
  let visible := env.header.modules.foldl (fun all m => if m.hasData then all.insert m.module else all) {}
  -- While a public declaration is added, Lean shows only what everybody sees. Here all that the file sees is meant.
  let new : Session :=
    { quick := isQuick, isLater := before?.isSome, file := env.setExporting false, imported := env.toKernelEnv,
      env := empty, visible, batch := if isQuick then 1 else 1000000000 }
  let some before := before? | return new
  let new := { new with modules := before.modules }
  if before.file.header.moduleNames != env.header.moduleNames then return new
  return { new with views := before.views, holders := before.holders }

private unsafe def judge (isQuick : Bool) (old new : Environment) (names : List Name) : IO String := do
  let session := if isQuick then quick else whole
  -- While it is at work, nobody else holds the session, and so it changes in place.
  let first ← match ← session.swap none with
    | none => newSession isQuick none new
    | some held =>
      -- An editor asks about one version of a text after the other, and the kernel forgets nothing.
      if held.outdated ≤ 1000 + held.library.size then pure held else newSession isQuick (some held) new
  let (answer, after) ← (ask old new names).run first
  if answer != anew then
    session.set (some after)
    return answer
  let (answer, after) ← (ask old new names).run (← newSession isQuick (some after) new)
  session.set (some after)
  return if answer == anew then s!"was not reached: {anew}" else answer

private def hasSafetyMark : Declaration → Bool
  | .axiomDecl v => v.isUnsafe
  | .defnDecl v => v.safety != .safe
  | .opaqueDecl v => v.isUnsafe
  | .mutualDefnDecl _ => true
  | .inductDecl _ _ _ isUnsafe => isUnsafe
  | _ => false

private def isOpen (decl : Declaration) : Bool :=
  Id.run <| decl.foldExprM (fun found e => return found || e.hasFVar || e.hasMVar) false

/-- Is Lean's own kernel asked about accepted declarations too? -/
initialize always : Bool ← return (← IO.getEnv "CETTA_KERNEL_REFEREE").isSome

private def isLimit : Kernel.Exception → Bool
  | .deterministicTimeout | .excessiveMemory | .deepRecursion => true
  | _ => false

/-- Unsafe and partial definitions prove nothing, and an open term is no declaration. Lean's own kernel answers for
them, and for nothing else. It is also the referee: it is asked after each refusal, and lends its words to it. -/
private unsafe def answer (env : Environment) (beats depth : USize) (decl : Declaration) (cancel : Option IO.CancelToken) :
    BaseIO (Except Kernel.Exception Environment) := do
  let official (_ : Unit) := addOfficial env beats depth decl cancel
  if hasSafetyMark decl || isOpen decl then
    counts.modify fun n => { n with official := n.official + 1 }
    return official ()
  let new ← match addUnchecked env decl with
    | .ok new => pure new
    | .error e =>
      counts.modify fun n => { n with malformed := n.malformed + 1 }
      return .error e
  let report (text : String) : BaseIO Unit := do
    let _ ← (IO.eprintln s!"DISAGREEMENT {decl.getTopLevelNames}: {text}").toBaseIO
  let ask (isQuick : Bool) : BaseIO String := do
    unless ← enterKernel cancel do return "interrupted"
    let said ← (judge isQuick env new decl.getTopLevelNames).toBaseIO
    leaveKernel
    match said with
    | .ok why => return why
    | .error e => return s!"was not reached: {e}"
  let count (why : String) : BaseIO Unit := counts.modify fun n => { n with
    asked := n.asked + 1
    refused := n.refused + (why.startsWith "refused").toNat
    undecided := n.undecided + (!why.startsWith "refused" && !why.isEmpty).toNat }
  -- What the quick kernel accepts holds. If it does not, it can be for the want of a proof.
  let first ← ask hasRecord
  if first == "interrupted" then return .error .interrupted
  if hasRecord && first.startsWith "refused" then
    -- If both refuse, nothing is left to decide.
    if let .error e := official () then
      if e matches .interrupted then return .error e
      unless isLimit e do
        count first
        return .error e
  let why ← if hasRecord && !first.isEmpty then ask false else pure first
  if why == "interrupted" then return .error .interrupted
  count why
  if why.isEmpty && !always then return .ok new
  match official () with
  | .ok _ =>
    if why.isEmpty then return .ok new
    counts.modify fun n => { n with onlyOther := n.onlyOther + 1 }
    report s!"only this kernel {why}"
    return .error (.other why)
  | .error e =>
    let gaveUp := isLimit e
    counts.modify fun n => { n with gaveUp := n.gaveUp + gaveUp.toNat }
    if !why.isEmpty || e matches .interrupted then return .error e
    if gaveUp then return .ok new
    counts.modify fun n => { n with onlyStock := n.onlyStock + 1 }
    report "only Lean's own kernel refuses"
    return .error e

set_option compiler.ignoreBorrowAnnotation true in
@[export cetta_kernel_add_decl]
unsafe def addDecl (env : Environment) (beats depth : USize) (decl : @& Declaration)
    (cancel : @& Option IO.CancelToken) : Except Kernel.Exception Environment :=
  unsafeBaseIO (answer env beats depth decl cancel)

@[export cetta_kernel_report]
def summary : BaseIO String := do
  let n ← counts.get
  let sessions := [← quick.get, ← whole.get].filterMap id
  let sum (f : Session → Nat) := (sessions.map f).sum
  return s!"kernel: asked {n.asked}, accepted {n.asked - n.refused - n.undecided}, refused {n.refused}, undecided {n.undecided}, \
    unsafe or open {n.official}, only this one refuses {n.onlyOther}, only Lean's refuses {n.onlyStock}, \
    Lean's gave up {n.gaveUp}, documents {sum (·.documents.toNat)}, names renamed {sum (·.renamed)}, \
    library checked {sum (·.checked)}, from the record {sum (·.recalled)}, malformed {n.malformed}"

end CettaKernel
