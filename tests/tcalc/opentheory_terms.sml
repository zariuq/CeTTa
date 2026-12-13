(* The stock primitive functions still decide every theorem. Retain the
   actual occurrence used as each premise, even for equal sequents. *)
structure StockThm = Thm

structure ProofRecord =
struct
  val out = ref TextIO.stdOut
  val active = ref false
  val reportFailures = ref false
  val counter = ref 0
  val terms : unit IntMap.map ref = ref (IntMap.new ())
  val types : unit IntMap.map ref = ref (IntMap.new ())
  val names : int NameMap.map ref = ref (NameMap.new ())
  val consts : int ConstMap.map ref = ref (ConstMap.new ())
  val ops : int TypeOpMap.map ref = ref (TypeOpMap.new ())

  fun start file =
    (terms := IntMap.new (); types := IntMap.new ();
     out := TextIO.openOut file; active := true)
  fun stop () = (active := false; TextIO.closeOut (!out))
  fun line tag fields =
    TextIO.output (!out, String.concatWith " " (tag :: List.map Int.toString fields) ^ "\n")
  fun list f xs = length xs :: List.map f xs
  fun pairs f g xs = length xs :: List.concat (List.map (fn (x,y) => [f x,g y]) xs)

  fun name n =
    case NameMap.peek (!names) n of
      SOME i => i
    | NONE =>
        let val i = NameMap.size (!names)
            val () = names := NameMap.insert (!names) (n,i)
            val s = Name.quotedToString n
        in line "N" (i :: List.map Char.ord (String.explode s)); i end

  fun symbol c =
    case ConstMap.peek (!consts) c of
      SOME i => i
    | NONE =>
        let val i = ConstMap.size (!consts)
            val () = consts := ConstMap.insert (!consts) (c,i)
            val tag = if Const.isEq c then "Eq"
                      else if Const.isSelect c then "Select"
                      else case Const.prov c of
                          TypeTerm.UndefProvConst => "Parameter"
                        | TypeTerm.DefProvConst _ => "Defined"
                        | TypeTerm.AbsProvConst _ => "AbsConst"
                        | TypeTerm.RepProvConst _ => "RepConst"
        in line tag [i, name (Const.name c)]; i end

  fun operator c =
    case TypeOpMap.peek (!ops) c of
      SOME i => i
    | NONE =>
        let val i = TypeOpMap.size (!ops)
            val () = ops := TypeOpMap.insert (!ops) (c,i)
            val tag = if TypeOp.isBool c then "Bool"
                      else if TypeOp.isFun c then "Fun"
                      else if TypeOp.isInd c then "Ind"
                      else case TypeOp.prov c of
                          TypeTerm.UndefProvOpTy => "Abstract"
                        | TypeTerm.DefProvOpTy _ => "DefinedType"
        in line tag [i, name (TypeOp.name c)]; i end

  fun ty t =
    let val i = Type.id t
    in
      case IntMap.peek (!types) i of
        SOME () => i
      | NONE =>
          (types := IntMap.insert (!types) (i, ());
           (case Type.dest t of
              TypeTerm.VarTy' x => line "YV" [i, name x]
            | TypeTerm.OpTy' (c,ls) => line "YO" (i :: operator c :: List.map ty ls));
           i)
    end

  fun tm t =
    let val i = Term.id t
    in
      case IntMap.peek (!terms) i of
        SOME () => i
      | NONE =>
          let val () = terms := IntMap.insert (!terms) (i, ())
              val a = ty (Term.typeOf t)
          in
            (case Term.dest t of
               TypeTerm.Var' v => line "V" [i,a,name (Var.name v)]
             | TypeTerm.Const' (c,_) => line "C" [i,a,symbol c]
             | TypeTerm.App' (f,x) => line "F" [i,a,tm f,tm x]
             | TypeTerm.Abs' (v,b) => line "L" [i,a,tm (Term.mkVar v),tm b]);
            i
          end
    end

  fun sequent s =
    tm (Sequent.concl s) :: list tm (TermAlphaSet.toList (Sequent.hyp s))

  fun attempt tag fields invoke =
    invoke () handle e =>
      (if !active andalso !reportFailures then line tag (fields ()) else (); raise e)

  fun emit tag fields th =
    if not (!active) then (th,0)
    else let val i = !counter + 1
             val () = counter := i
             val () = line tag (i :: (sequent (StockThm.sequent th) @ fields ()))
         in (th,i) end

  fun substitution sub =
    let val (tys,terms) = TermSubst.dest sub
    in pairs name ty (NameMap.toList (TypeSubst.dest tys)) @
       pairs (tm o Term.mkVar) tm (VarMap.toList terms) end
end

structure Thm : sig include Thm val address : thm -> int end =
struct
  open StockThm
  open ProofRecord
  type thm = StockThm.thm * int
  fun address (_,i) = i
  fun dest (th,_) = StockThm.dest th
  fun axioms (th,_) = StockThm.axioms th
  fun sequent (th,_) = StockThm.sequent th
  fun hyp (th,_) = StockThm.hyp th
  fun concl (th,_) = StockThm.concl th
  fun compare ((a,_),(b,_)) = StockThm.compare (a,b)
  fun equal (a,_) (b,_) = StockThm.equal a b
  fun dealphaCompare ((a,_),(b,_)) = StockThm.dealphaCompare (a,b)
  fun dealphaEqual (a,_) (b,_) = StockThm.dealphaEqual a b
  fun ppWithGrammar g s (a,_) = StockThm.ppWithGrammar g s a
  fun ppWithShow s (a,_) = StockThm.ppWithShow s a
  fun pp (a,_) = StockThm.pp a
  fun toString (a,_) = StockThm.toString a

  fun axiom s = emit "Axiom" (fn () => [if Sequent.isStandardAxiom s then 1 else 0])
    (attempt "RefusedAxiom" (fn () => ProofRecord.sequent s) (fn () => StockThm.axiom s))
  fun abs v (a,i) = emit "Abs" (fn () => [tm (Term.mkVar v),i])
    (attempt "RefusedAbs" (fn () => [tm (Term.mkVar v),i]) (fn () => StockThm.abs v a))
  fun app (a,i) (b,j) = emit "App" (fn () => [i,j]) (StockThm.app a b)
  fun assume p = emit "Assume" (fn () => [tm p]) (StockThm.assume p)
  fun betaConv t = emit "Beta" (fn () => [tm t]) (StockThm.betaConv t)
  fun deductAntisym (a,i) (b,j) = emit "Deduct" (fn () => [i,j]) (StockThm.deductAntisym a b)
  fun eqMp (a,i) (b,j) = emit "EqMp" (fn () => [i,j])
    (attempt "RefusedEqMp" (fn () => [i,j]) (fn () => StockThm.eqMp a b))
  fun refl t = emit "Refl" (fn () => [tm t]) (StockThm.refl t)
  fun subst s (a,i) = emit "Subst" (fn () => i :: substitution s) (StockThm.subst s a)
  fun defineConst n t =
    let val (c,a) = StockThm.defineConst n t
    in (c, emit "Define" (fn () => [symbol c,tm t]) a) end
  fun defineTypeOp n abs rep vars (a,i) =
    let val (t,x as {abs=ac},y as {rep=rc},b,c) = StockThm.defineTypeOp n abs rep vars a
        fun info () = i :: operator t :: symbol ac :: symbol rc :: List.map name vars
    in (t,x,y,emit "AbsRep" info b,emit "RepAbs" info c) end
end
