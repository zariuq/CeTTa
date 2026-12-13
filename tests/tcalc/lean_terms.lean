import Lean

/- This adapter reads stock kernel expressions. The theorem names and terms come
   from the input file. A reflexivity proof under parameters exposes the typed
   equality of the two closed abstractions. -/
namespace TransformReadback
open Lean

private def label (x : Name) (used : List String) : String := Id.run do
  let mut name := x.toString
  if x.isAnonymous || name.isEmpty || !name.toList.all Lean.isIdRest then
    name := "arg"
  while used.contains name do
    name := name ++ "x"
  return name

private def level : Level → Except String String
  | .zero => pure "(\"lean:zero\")"
  | .succ u => do return s!"(\"lean:succ\" {← level u})"
  | _ => throw "expected a literal level"

private def nameTerm : Name → Except String String
  | .anonymous => pure "(\"lean:anonymous\")"
  | .str base part => do
    unless ["Nat", "zero", "id"].contains part do throw s!"undeclared constant component {part}"
    return s!"(\"lean:str\" {← nameTerm base} (\"{part}\"))"
  | _ => throw "expected a string name"

private partial def wire (e : Expr) (bound : List String := []) : Except String String := do
  match e.consumeMData with
  | .sort u => return s!"(\"lean:sort\" {← level u})"
  | .const symbol us =>
    let args ← us.mapM level
    return s!"(\"lean:const\" {← nameTerm symbol} ({String.intercalate " " ("(Vec \"Level\")" :: args)}))"
  | .bvar i =>
    let some n := bound[i]? | throw "free index in the source"
    return n
  | .app f a => return s!"(\"lean:app\" {← wire f bound} {← wire a bound})"
  | .forallE n A b _ | .lam n A b _ =>
    let x := label n bound
    let kind := if e.consumeMData.isLambda then "lean:lam" else "lean:pi"
    return s!"(\"{kind}\" {← wire A bound} ({x}. {← wire b (x :: bound)}))"
  | other => throw s!"unhandled source term {other}"

private partial def endpoints (ty proof : Expr) : Except String (Expr × Expr × Expr) := do
  match ty.consumeMData, proof.consumeMData with
  | .forallE n A B bi, .lam m _ v bj =>
    let (a, b, T) ← endpoints B v
    return (mkLambda m bj A a, mkLambda m bj A b, mkForall n bi A T)
  | .app (.app (.app (.const ``Eq _) T) a) b, v =>
    unless v.isAppOf ``rfl || v.isAppOf ``Eq.refl do
      throw "expected a reflexivity proof"
    return (a, b, T)
  | _, _ => throw "expected a closed equality proof"

def emit (n : Name) (reflexivity := false) : CoreM Unit := do
  let decl ← getConstInfo n
  let some proof := decl.value? true | throwError "missing proof for {n}"
  -- The fixture supplies zero and its successor. Request the level-zero
  -- instance of a universe-polymorphic source declaration.
  let us := decl.levelParams.map fun _ => Level.zero
  let proof := proof.instantiateLevelParams decl.levelParams us
  let ty := decl.instantiateTypeLevelParams us
  let parts := if reflexivity then endpoints ty proof else .ok (proof, proof, ty)
  let .ok (a, b, T) := parts | throwError "unsupported proof for {n}"
  let fields := [a, b, T].mapM fun e => wire e
  let .ok terms := fields | throwError "unsupported terms in {n}"
  IO.println ("SOURCE " ++ (toJson (n.toString :: terms)).compress)

/- The general kernel receives Lean's actual Expr constructors. Keep names
   component by component so a numeral and a string of digits stay distinct.
   The environment is read before the declarations to be checked. -/
namespace KernelSource

private def node (kind : String) (fields : List Json := []) :=
  Json.arr (toJson kind :: fields).toArray

private def nameParts : Name → List Json
  | .anonymous => []
  | .str n s => toJson s :: nameParts n
  | .num n i => toJson i :: nameParts n

private def symbol (n : Name) := node "name" [toJson (nameParts n).reverse]
private def count (i : Nat) := node "count" [toJson i]
private def flag (b : Bool) := node (if b then "bool.t" else "bool.f")

private def items (kind : String) (xs : List Json) : Json :=
  xs.foldr (fun a l => node (kind ++ ".cons") [a,l]) (node (kind ++ ".nil"))

private def universeOf (params : List Name) : Level → Except String Json
  | .zero => pure (node "lv.zero")
  | .succ u => do return node "lv.succ" [← universeOf params u]
  | .max u v => do return node "lv.max" [← universeOf params u, ← universeOf params v]
  | .imax u v => do return node "lv.imax" [← universeOf params u, ← universeOf params v]
  | .param u => do
    let some i := params.idxOf? u | throw s!"unbound level {u}"
    return node "lv.param" [count i]
  | .mvar _ => throw "unassigned level"

private def binder (n : Name) (bi : BinderInfo) : Json :=
  let k := match bi with
    | .default => "default" | .implicit => "implicit"
    | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"
  node "binder" [symbol n, toJson k]

private partial def expression (params : List Name) (e : Expr) : Except String Json := do
  let child := expression params
  match e.consumeMData with
  | .bvar i => return node "e.bvar" [count i]
  | .sort u => return node "e.sort" [← universeOf params u]
  | .const n us => return node "e.const" [symbol n, items "lvs" (← us.mapM (universeOf params))]
  | .app f a => return node "e.app" [← child f, ← child a]
  | .lam n A b bi => return node "e.lam" [← child A, ← child b, binder n bi]
  | .forallE n A b bi => return node "e.pi" [← child A, ← child b, binder n bi]
  | .letE n A v b nd => return node "e.let" [← child A, ← child v, ← child b, node "let" [symbol n, toJson nd]]
  | .proj n i x => return node "e.proj" [symbol n, count i, ← child x]
  | .lit (.natVal n) => return node "e.nat" [node "num" [toJson n]]
  | .lit (.strVal s) => return node "e.str" [node "text" [toJson s]]
  | _ => throw "expected a closed kernel expression"

private def safety : DefinitionSafety → Json
  | .safe => node "safety.safe"
  | .unsafe => node "safety.unsafe"
  | .partial => node "safety.partial"

-- Reducibility hints are readback metadata. The typed declaration in this
-- calculus depends on the type, value, universe parameters and safety.
private def hints : ConstantInfo → Json
  | .defnInfo d =>
    match d.hints with
    | .regular height => node "regular" [toJson height.toNat]
    | .opaque => node "opaque"
    | .abbrev => node "abbrev"
  | _ => Json.null

private def record (ci : ConstantInfo) : Except String Json := do
  let expr := expression ci.levelParams
  let fields := [symbol ci.name, count ci.levelParams.length, ← expr ci.type]
  match ci with
  | .defnInfo d => return node "ci.defnInfo" (fields ++ [← expr d.value, safety d.safety])
  | .thmInfo d => return node "ci.thmInfo" (fields ++ [← expr d.value])
  | .axiomInfo d => return node "ci.axiomInfo" (fields ++ [flag d.isUnsafe])
  | .opaqueInfo d => return node "ci.opaqueInfo" (fields ++ [← expr d.value, flag d.isUnsafe])
  | .quotInfo d =>
    let kind := match d.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    return node "ci.quotInfo" (fields ++ [node ("qk." ++ kind)])
  | .ctorInfo d => return node "ci.ctorInfo" (fields ++ [symbol d.induct, count d.cidx,
      count d.numParams, count d.numFields, flag d.isUnsafe])
  | .inductInfo d => return node "ci.inductInfo" (fields ++
      [count d.numParams, count d.numIndices, count d.numNested, items "names" (d.all.map symbol),
       items "names" (d.ctors.map symbol), flag d.isRec, flag d.isReflexive, flag d.isUnsafe])
  | .recInfo d =>
    let rules ← d.rules.mapM fun r => do
      return node "rr.mk" [symbol r.ctor, count r.nfields, ← expr r.rhs]
    return node "ci.recInfo" (fields ++ [items "names" (d.all.map symbol), count d.numParams,
      count d.numIndices, count d.numMotives, count d.numMinors, items "rules" rules, flag d.k,
      flag d.isUnsafe])

private def keys : List (String × Name) :=
  [("quot", ``Quot), ("quotMk", ``Quot.mk), ("quotLift", ``Quot.lift), ("quotInd", ``Quot.ind),
   ("eq", ``Eq), ("nat", ``Nat), ("natZero", ``Nat.zero), ("natSucc", ``Nat.succ),
   ("bool", ``Bool), ("boolTrue", ``Bool.true), ("boolFalse", ``Bool.false), ("natAdd", ``Nat.add),
   ("natSub", ``Nat.sub), ("natMul", ``Nat.mul), ("natPow", ``Nat.pow), ("natShiftLeft", ``Nat.shiftLeft),
   ("natBeq", ``Nat.beq), ("natBle", ``Nat.ble), ("string", ``String),
   ("stringOfList", ``String.ofList), ("char", ``Char), ("charOfNat", ``Char.ofNat),
   ("list", ``List), ("listNil", ``List.nil), ("listCons", ``List.cons)]

def before (roots : List Name) : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  for n in roots do
    if env.find? n |>.isSome then throwError "expected fresh name {n}"
  let names := keys.map fun (label,n) =>
    node "tuple" [node ("kn." ++ label), node "opt.some" [node "Name", symbol n]]
  IO.println ("HOST " ++ (Json.mkObj [("absent", toJson (roots.map symbol)),
    ("keys", toJson names), ("quotient", flag env.quotInit)]).compress)

def imported (names : List Name) : CoreM Unit := do
  for n in names do
    let data ← ofExcept (record (← getConstInfo n))
    IO.println ("IMPORTED " ++ data.compress)

private def dependencies (roots : Array Name) (excluded : List Name := []) :
    CoreM (Array Json × Array Json × Array Json) := do
  let env := (← getEnv).toKernelEnv
  let mut dependencies := #[]
  let mut own := #[]
  let mut reductions := #[]
  let mut work := roots
  let mut seen : NameSet := {}
  while let some m := work.back? do
    work := work.pop
    if seen.contains m || excluded.contains m then continue
    let some c := env.find? m | throwError "unknown dependency {m}"
    seen := seen.insert m
    dependencies := dependencies.push (← ofExcept (record c))
    work := work ++ c.type.getUsedConstants
    if let .defnInfo d := c then work := work ++ d.value.getUsedConstants
    if env.constants.map₂.contains m then
      own := own.push (node "local" [symbol m, toJson (c.levelParams.map symbol),
        toJson ((← collectAxioms m).map symbol)])
      reductions := reductions.push (node "hint" [symbol m, hints c])
      if let some value := c.value? true then work := work ++ value.getUsedConstants
  return (dependencies, own, reductions)

def emit (n : Name) (reflexivity : Bool) : CoreM Unit := do
  let ci ← getConstInfo n
  let some proof := ci.value? true | throwError "missing value for {n}"
  let values := if reflexivity then endpoints ci.type proof else .ok (proof, proof, ci.type)
  let .ok (a,b,t) := values | throwError "no comparison for {n}"
  let terms ← ofExcept ([a,b,t].mapM (expression ci.levelParams))
  let decl ← ofExcept (record ci)
  let (dependencies, own, reductions) ← dependencies (ci.type.getUsedConstants ++ proof.getUsedConstants)
  IO.println ("DECL " ++ (Json.mkObj [("label", toJson n.toString), ("record", decl),
    ("parameters", toJson (ci.levelParams.map symbol)), ("hints", hints ci), ("localHints", toJson reductions),
    ("comparison", toJson terms), ("dependencies", toJson dependencies), ("local", toJson own),
    ("axioms", toJson ((← collectAxioms n).map symbol))]).compress)

private partial def telescope (e : Expr) : List Expr × Expr :=
  match e.consumeMData with
  | .forallE _ a b _ =>
    let (xs, body) := telescope b
    (a :: xs, body)
  | body => ([], body)

/-- Read one non-nested block, retaining each declared domain under its
original telescope. The level of a field is inferred in the opened
context. The authored block checker verifies these candidate annotations. -/
def block (n : Name) : MetaM Unit := do
  let .inductInfo top ← getConstInfo n | throwError "expected a type former {n}"
  if top.numNested != 0 then throwError "nested block {n}"
  let names := top.all
  let ps := top.levelParams
  let expr := expression ps
  let exprs := fun es => do return items "es" (← ofExcept (es.mapM expr))
  let mut records := #[]
  let mut ctors := #[]
  let mut types := #[]
  let mut refs := #[]
  for owner in names do
    let info ← getConstInfo owner
    let .inductInfo v := info | throwError "expected a type former {owner}"
    unless v.levelParams == ps && v.numParams == top.numParams do
      throwError "parameter mismatch in {n}"
    records := records.push (← ofExcept (record info))
    refs := refs ++ info.type.getUsedConstants
    let (domains, .sort level) := telescope v.type | throwError "expected a sort for {owner}"
    let mut cases := #[]
    for c in v.ctors do
      let ci ← getConstInfo c
      let .ctorInfo ctor := ci | throwError "expected a constructor {c}"
      ctors := ctors.push (← ofExcept (record ci))
      refs := refs ++ ci.type.getUsedConstants
      let (inputs, returnTy) := telescope ctor.type
      let levels ← Meta.forallTelescope ctor.type fun xs _ => do
        let mut us := #[]
        for x in xs.extract v.numParams xs.size do
          let .sort u ← Meta.whnf (← Meta.inferType (← Meta.inferType x))
            | throwError "expected a field type in {c}"
          us := us.push u
        return us
      let fs := inputs.drop v.numParams
      unless levels.size == fs.length && returnTy.getAppFn.constName? == some owner do
        throwError "unexpected constructor telescope {c}"
      let mut fields := #[]
      for dom in fs, u in levels do
        let (bound, result) := telescope dom
        let kind ← match result.getAppFn.constName?.bind (names.idxOf? ·) with
          | none => pure (node "fk.nonrec")
          | some i => do
            let args ← exprs (result.getAppArgs.toList.drop v.numParams)
            pure (node "fk.rec" [← exprs bound, count i, args])
        let ty ← ofExcept (expr dom)
        fields := fields.push (node "field.mk" [ty, ty, ← ofExcept (universeOf ps u), kind])
      cases := cases.push (node "ctor.mk" [symbol c, ← exprs (inputs.take v.numParams),
        items "fields" fields.toList, ← exprs (returnTy.getAppArgs.toList.drop v.numParams)])
    types := types.push (node "ity.mk" [symbol owner, ← ofExcept (expr v.type),
      ← exprs (domains.drop v.numParams), ← ofExcept (universeOf ps level), items "ctors" cases.toList,
      node "cont.none"])
  records := records ++ ctors
  for owner in names do
    records := records.push (← ofExcept (record (← getConstInfo (.str owner "rec"))))
  let parameters ← exprs ((telescope top.type).1.take top.numParams)
  let data := node "ind.decl" [count ps.length, parameters, items "itys" types.toList]
  let (deps, own, reductions) ← dependencies refs names
  IO.println ("BLOCK " ++ (Json.mkObj [("label", toJson n.toString),
    ("parameters", toJson (ps.map symbol)), ("declaration", node "d.induct" [flag top.isUnsafe, data]),
    ("dependencies", toJson deps), ("local", toJson own), ("localHints", toJson reductions),
    ("records", toJson records)]).compress)

def quotient : CoreM Unit := do
  let records ← [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind].mapM fun n =>
    do ofExcept (record (← getConstInfo n))
  IO.println ("BLOCK " ++ (Json.mkObj [("label", toJson "Quot"),
    ("parameters", toJson ([] : List Json)), ("declaration", node "d.quot"),
    ("records", toJson records)]).compress)

/- A failed elaboration has no proof to export. Submit the ill-typed
   kernel expressions separately so both checkers see the same inputs. -/
def controls : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let tt := mkConst ``Bool.true
  let zero := mkRawNatLit 0
  let eq01 := mkApp3 (mkConst ``Eq [.succ .zero]) nat zero (mkRawNatLit 1)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) nat zero
  let claim := mkForall `P .default (mkSort .zero)
    (mkForall `Q .default (mkSort .zero) (mkForall `h .default (mkBVar 1) (mkBVar 1)))
  let wrong := mkLambda `P .default (mkSort .zero)
    (mkLambda `Q .default (mkSort .zero) (mkLambda `h .default (mkBVar 1) (mkBVar 0)))
  for (n,t,v,isThm) in [(`TypeMismatch,nat,tt,false),
      (`BadApplication,nat,mkApp (mkConst ``Nat.succ) tt,false),
      (`FailedReflexivity,eq01,refl,true), (`WrongConclusion,claim,wrong,true)] do
    let c : ConstantVal := ⟨n,[],t⟩
    let (decl,info) : Declaration × ConstantInfo :=
      if isThm then
        let d : TheoremVal := {c with value := v}
        (.thmDecl d, .thmInfo d)
      else
        let d : DefinitionVal := {c with value := v, hints := .abbrev, safety := .safe}
        (.defnDecl d, .defnInfo d)
    match env.addDeclCore 0 0 decl none with
    | .error (.declTypeMismatch ..) | .error (.appTypeMismatch ..) => pure ()
    | _ => throwError "expected a type error for {n}"
    IO.println ("REJECTED " ++ (← ofExcept (record info)).compress)

end KernelSource

end TransformReadback
