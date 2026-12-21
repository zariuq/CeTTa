open Hol_lib;;
open Bridge;;
open Atp;;

(* Each prepared clause is a theorem. The searcher can only refer to
   its row and instantiate the freshly specialized parameters. *)
let as_clause tab vs th =
  let encode,params = encoded tab vs in
  let lit t =
    let sign,a = if is_neg t then "neg",dest_neg t else "pos",t in
    let body =
      if is_eq a && type_of(lhs a) <> bool_ty then
        let l,r = dest_eq a in
        let left = encode l in let right = encode r in Tuple [Tag "eq";left;right]
      else Tuple [Tag "Holds";encode a] in
    Tuple [Tag sign;body] in
  let image = Tuple (List.map lit (disjuncts (concl th))) in
  let used = params() in
  {row=th;params=used;image=image};;

let clauses tab th =
  let vs,opened = specialize [] th in
  let cnf = CONV_RULE (NNF_CONV THENC WEAK_CNF_CONV) opened in
  List.map (as_clause tab vs) (CONJUNCTS cnf);;

(* Walk a disjunction in source order. The selected literal is identified
   by occurrence, including in a clause with identical disjuncts. *)
let cases th f =
  let i = ref 0 in
  let rec go t =
    if is_disj (concl t) then
      let l,r = dest_disj (concl t) in
      let a = go (ASSUME l) in let b = go (ASSUME r) in DISJ_CASES t a b
    else let k = !i in incr i; f k t in
  go th;;
let rec inject clauses i th =
  match clauses with
  | [] -> failwith "empty injection"
  | [x] -> if i=0 && aconv (concl th) x then th else failwith "disjunct mismatch"
  | x::xs ->
    if i=0 then
      (if not (aconv (concl th) x) then failwith "wrong literal";
       DISJ1 th (list_mk_disj xs))
    else DISJ2 x (inject xs (i-1) th);;
let drop i xs = List.filteri (fun j _ -> i<>j) xs;;
let skip i j = if j<i then j else j-1;;
let taken t i = List.nth (disjuncts (concl t)) i;;
let orient d th = match d with
  | Tag "LR" -> th | Tag "RL" -> SYM th | _ -> failwith "orientation";;
let equation_of = function [] -> `F` | xs -> list_mk_disj xs;;

(* A predicate uses Holds(t), and equality has two term children.
   Below each term, At(sort,Ap(fn,arg)) introduces two coordinates.
   Check the chosen site against the actual HOL syntax at every step. *)
let lift eq lit path =
  let rec below t = function
    | [] -> if aconv (lhs (concl eq)) t then eq else failwith "hole differs"
    | Numeral 1::Numeral 0::ds ->
        let f,a = dest_comb t in AP_THM (below f ds) a
    | Numeral 1::Numeral 1::ds ->
        let f,a = dest_comb t in AP_TERM f (below a ds)
    | _ -> failwith "bad term path" in
  let prop = if is_neg lit then dest_neg lit else lit in
  let result =
    if is_eq prop && type_of(lhs prop) <> bool_ty then
      let op,right = dest_comb prop in
      match path with
      | Numeral 0::ds ->
          let c,left = dest_comb op in AP_THM (AP_TERM c (below left ds)) right
      | Numeral 1::ds -> AP_TERM op (below right ds)
      | _ -> failwith "equality path"
    else match path with
      | Numeral 0::ds -> below prop ds
      | _ -> failwith "predicate path" in
  if is_neg lit then AP_TERM (rator lit) result else result;;

(* Each branch is either a selected premise, or its literal survives.
   There is no rewrite search or unification during replay. *)
let binary (p,i) (q,j) operation =
  let l = taken p i and r = taken q j in
  let cl = drop i (disjuncts (concl p)) and cr = drop j (disjuncts (concl q)) in
  let selected,k =
    match operation with
    | None -> let bot = opposite (ASSUME l) (ASSUME r) in
              [],CONTR (equation_of (cl @ cr)) bot
    | Some (d,path) ->
        let lifted = lift (orient d (ASSUME l)) r path in
        let newlit = EQ_MP lifted (ASSUME r) in [concl newlit],newlit in
  let left = List.length selected in
  let right = left + List.length cl in
  let child = selected @ cl @ cr in
  cases p (fun u x ->
    if i<>u then inject child (left + skip i u) x
    else cases q (fun v y ->
           if j<>v then inject child (right + skip j v) y
           else
             let th = PROVE_HYP x (PROVE_HYP y k) in
             if left=0 then th else inject child 0 th));;

let delete (th,i) =
  let rest = drop i (disjuncts (concl th)) in
  cases th (fun j t ->
    if i<>j then inject rest (skip i j) t
    else let a = lhs (dest_neg (concl t)) in
         CONTR (equation_of rest) (opposite t (REFL a)));;

let factor (th,i) j directions =
  if i=j then failwith "factoring needs two occurrences";
  let a = taken th i and b = taken th j in
  let keep,select =
    match directions with
    | None ->
        if not (aconv a b) then failwith "factoring different atoms";
        [a],(fun _ x -> x)
    | Some (dir,other) ->
        let first = orient dir (ASSUME a) and second = orient other (ASSUME b) in
        let s,t = dest_eq (concl first) and s',u = dest_eq (concl second) in
        if not (aconv s s') then failwith "different equality roots";
        let e = mk_eq(t,u) and f = concl second in
        let select k x =
          if k=j then DISJ2 (mk_neg e) (orient other x)
          else DISJ_CASES (SPEC e EXCLUDED_MIDDLE)
              (DISJ2 (mk_neg e) (TRANS (orient dir x) (ASSUME e)))
              (DISJ1 (ASSUME (mk_neg e)) f) in
        [mk_neg e;f],select in
  let rest = List.filteri (fun k _ -> k<>i && k<>j) (disjuncts (concl th)) in
  let out = keep @ rest in
  cases th (fun k x ->
    if k=i || k=j then
      let got = select k x in
      (match keep with
       | [_] -> inject out 0 got
       | _ -> DISJ_CASES got (inject out 0 (ASSUME (List.hd keep)))
                              (inject out 1 (ASSUME (List.nth keep 1))))
    else let n = k - (if i<k then 1 else 0) - (if j<k then 1 else 0) in
         inject out (List.length keep + n) x);;

let rec term_argument = function
  | Tuple [Tag "gc:c";c] -> c
  | Tuple [Tag "gc:t";f;Tuple xs] -> Tuple (f::List.map term_argument xs)
  | Tuple [Tag "Param";Numeral _] as term -> term
  | Tag "cx:parameter" as term -> term
  | _ -> failwith "invalid instantiation";;

let replay tab inputs premises goal article =
  let expected,proof = match article with
   | Tuple [Tag "Found";Numeral s;Numeral q;p] -> Some(s,q),p
   | p -> None,p in
  match proof with
  | Tuple [Tag "Proof";Numeral _;Numeral _;Numeral root;Tuple steps] ->
    let store = Hashtbl.create 32 in
    let prices = Hashtbl.create 32 in
    let plus x y = if y > max_int - x then failwith "oversized proof" else x+y in
    let read = function
      | Tuple [Tag "Step";Numeral i;Numeral n;op] ->
          if Hashtbl.mem store i then failwith "duplicate proof row";
          let size = ref 1 and eq = ref 0 in
          let record = match op with
          | Tuple [Tag "Input";Numeral index] -> List.nth inputs index
          | _ ->
             let slots = Hashtbl.create 8 in
             let bind k ty =
               if k<0 || k>=n then failwith "unknown parameter";
               match Hashtbl.find_opt slots k with
               | Some tm -> if type_of tm <> ty then failwith "mixed types" else tm
               | None -> let v = genvar ty in Hashtbl.add slots k v; v in
             let parent = function
               | Tuple [Tag "Parent";Numeral id;Numeral ix;Tuple args] ->
                   let s,q = Hashtbl.find prices id in
                   size := plus !size s; eq := plus !eq q;
                   instantiate bind tab (Hashtbl.find store id) (List.map term_argument args),ix
               | _ -> failwith "expected a parent" in
             let row = match op with
               | Tuple [Tag "Resolve";a;b] -> binary (parent a) (parent b) None
               | Tuple [Tag "Super";a;d;b;Tuple path] -> incr eq; binary (parent a) (parent b) (Some (d,path))
               | Tuple [Tag "Delete";p] -> delete (parent p)
               | Tuple [Tag "Factor";p;Numeral j] -> factor (parent p) j None
               | Tuple [Tag "EqFactor";p;d;Numeral j;f] -> factor (parent p) j (Some (d,f))
               | _ -> failwith "unknown inference" in
             if Hashtbl.length slots <> n then failwith "unused parameter";
             {row=row;params=List.init n (Hashtbl.find slots);image=Tuple []} in
          if List.length record.params <> n then failwith "parameter count";
          Hashtbl.add prices i (!size,!eq); Hashtbl.add store i record
      | _ -> failwith "expected a proof step" in
    List.iter read steps;
    let last = Hashtbl.find store root in
    if expected <> None && expected <> Some (Hashtbl.find prices root) then failwith "proof accounting";
    if concl last.row <> `F` then failwith "missing empty clause";
    finish premises goal (CCONTR goal last.row)
  | other -> failwith ("no superposition proof: " ^ show other);;

type approach = Given of int | Chain of int * int | Tree of int * int;;
let superposition ths goal =
  let tab = table () in
  let roots = clauses tab (ASSUME (mk_neg goal)) in
  let sources = List.concat (List.map CONJUNCTS ths) in
  let rows = roots @ List.concat (List.map (clauses tab) sources) in
  let raw = Tuple (List.map (fun x -> x.image) rows) in
  let rootids = Tuple (List.mapi (fun n _ -> Numeral n) roots) in
  let find engine order select method_ =
    let name,mode,limit = match method_ with
      | Given b -> "plan:superpose",Tag "lightest",[Numeral b]
      | Chain (s,q) -> "plan:chain",Tuple [Tag "chain";rootids],[Numeral s;Numeral q]
      | Tree (s,q) -> "plan:chain",Tag "tree",[Numeral s;Numeral q] in
    let policy = Tuple ([mode;Tag order;Tag select] @ limit) in
    Engine.call engine name (Tuple [Tag "Request";Tag "typed";policy;raw]) in
  find,replay tab rows ths goal;;
