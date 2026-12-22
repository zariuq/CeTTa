open Hol_lib;;
open Bridge;;

(* A table belongs to a single goal. Rigid constants, variables and
   closed abstractions stay in HOL, with their checked types. *)
type table = {
  ids : (term,int) Hashtbl.t; terms : (int,term) Hashtbl.t;
  sorts : (hol_type,int) Hashtbl.t; types : (int,hol_type) Hashtbl.t;
  arbitrary : (hol_type,term) Hashtbl.t; mutable nextvar : int
};;
let table () = {ids=Hashtbl.create 32; terms=Hashtbl.create 32;
                sorts=Hashtbl.create 16; types=Hashtbl.create 16;
                arbitrary=Hashtbl.create 8; nextvar=0};;
let put tab tm =
  try Hashtbl.find tab.ids tm with Not_found ->
    let i = Hashtbl.length tab.ids in
    Hashtbl.add tab.ids tm i; Hashtbl.add tab.terms i tm; i;;
let sort tab ty =
  try Hashtbl.find tab.sorts ty with Not_found ->
    let i = Hashtbl.length tab.sorts in
    Hashtbl.add tab.sorts ty i; Hashtbl.add tab.types i ty; i;;
let fresh tab = let n = tab.nextvar in tab.nextvar <- n+1; Unknown n;;
let rec show = function
  | Numeral i -> string_of_int i | Tag s -> s | Text s -> Printf.sprintf "%S" s | Unknown i -> "$" ^ string_of_int i
  | Tuple xs -> "(" ^ String.concat " " (List.map show xs) ^ ")";;

(* The order of parameters is the order of the first occurrence in
   the projected row. Keep the table local even for equal printed names. *)
type source = { row : thm; params : term list; image : data };;
let encoded tab schematics =
  let seen = ref [] in
  let rec encode tm =
    let ty = sort tab (type_of tm) in
    let body =
      if List.mem tm schematics then
        (try List.assoc tm !seen with Not_found ->
          let slot = fresh tab in seen := (tm,slot)::!seen; slot)
      else if is_comb tm then
        let l,r = dest_comb tm in
        let fn = encode l in let arg = encode r in Tuple [Tag "Ap";fn;arg]
      else if is_abs tm && List.exists (fun x -> vfree_in x tm) schematics
      then failwith "schematic variable under a lambda"
      else Numeral (put tab tm) in
    Tuple [Tag "At";Numeral ty;body] in
  encode, (fun () -> List.rev_map fst !seen);;

let no_param _ _ = failwith "unexpected inference parameter";;
let rec decode_with resolve tab ty = function
  | Tuple [Tag "Param";Numeral i] -> resolve i ty
  | Tag "cx:parameter" ->
      (try Hashtbl.find tab.arbitrary ty with Not_found ->
       let x = genvar ty in Hashtbl.add tab.arbitrary ty x; x)
  | Numeral i ->
      let tm = Hashtbl.find tab.terms i in
      if type_of tm <> ty then failwith "leaf type" else tm
  | Tuple [Tag "Ap";fn;arg] ->
      let tm = mk_comb (decode_term resolve tab fn,decode_term resolve tab arg) in
      if type_of tm <> ty then failwith "application type" else tm
  | _ -> failwith "object term"
and decode_term resolve tab = function
  | Tuple [Tag "At";Numeral i;body] ->
     decode_with resolve tab (Hashtbl.find tab.types i) body
  | _ -> failwith "term";;
let instantiate resolve tab source args =
  let subst = List.map2 (fun p a -> decode_with resolve tab (type_of p) a,p) source.params args in
  INST subst source.row;;

let instance tab source args = instantiate no_param tab source args;;

let rec specialize rev th =
  if is_forall (concl th) then
    let v = genvar (type_of (fst (dest_forall (concl th)))) in
    specialize (v::rev) (SPEC v th)
  else List.rev rev,th;;

let connection_row tab th =
  let variables,opened = specialize [] th in
  let row = CONV_RULE NNF_CONV opened in
  let encode,params = encoded tab variables in
  let rec nnf t =
    if is_conj t || is_disj t then
      let a,b = if is_conj t then dest_conj t else dest_disj t in
      let l = nnf a in let r = nnf b in
      Tuple [Tag (if is_conj t then "And" else "Or");l;r]
    else if is_forall t || is_exists t then failwith "inner quantifier"
    else if t = `F` then Tuple [Tag "Bottom"]
    else if is_neg t then Tuple [Tag "neg";encode (dest_neg t)]
    else Tuple [Tag "pos";encode t] in
  let image = nnf (concl row) in {row=row;params=params();image=image};;

let finish premises goal result =
  if not (aconv (concl result) goal) then failwith "wrong conclusion";
  if not (List.for_all (fun h -> List.exists (aconv h) (List.concat (List.map hyp premises)))
          (hyp result)) then failwith "foreign hypothesis";
  result;;

let opposite a b =
  if is_neg (concl a) then MP (NOT_ELIM a) b
  else MP (NOT_ELIM b) a;;

let connect tab rows premises goal evidence =
  let root,actions,uses = match evidence with
    | Tuple [Tag "Evidence";Tuple [Tag "Connection";Numeral start;Tuple acts];Tuple args] ->
       start,ref acts,ref args
    | _ -> failwith ("connection: "^show evidence) in
  let take s = match !s with
    | [] -> failwith "missing action or instantiation"
    | x::xs -> s := xs; x in
  let get i = match take uses with
    | Tuple args -> instance tab (List.nth rows i) args
    | _ -> failwith "row arguments" in
  let rec solve path th =
    match take actions with
    | Tag "Close" -> if concl th = `F` then th else failwith "expected falsity"
    | Tag "Split" ->
        let a,b = dest_disj (concl th) in
        let p = solve path (ASSUME a) in let q = solve path (ASSUME b) in
        DISJ_CASES th p q
    | Tag "Left" -> solve path (CONJUNCT1 th)
    | Tag "Right" -> solve path (CONJUNCT2 th)
    | Tuple [Tag "Reduce";Numeral i] -> opposite th (List.nth path i)
    | Tuple [Tag "Extend";Numeral i;Tuple route] -> focus path th (get i) route
    | _ -> failwith "invalid connection"
  and focus path th other = function
    | [] -> opposite th other
    | Tag dir::ds when dir="L" || dir="R" ->
        if is_conj (concl other) then
          focus path th (if dir="L" then CONJUNCT1 other else CONJUNCT2 other) ds
        else
          let a,b = dest_disj (concl other) in
          let p = focus path th (ASSUME (if dir="L" then a else b)) ds in
          let q = solve (th::path) (ASSUME (if dir="L" then b else a)) in
          if dir="L" then DISJ_CASES other p q else DISJ_CASES other q p
    | _ -> failwith "bad route" in
  let contradiction = solve [] (get root) in
  if !actions <> [] || !uses <> [] then failwith "trailing witness";
  finish premises goal (CCONTR goal contradiction);;

type strategy = Depth | Forward of int;;
let connections ths goal =
  let tab = table () in
  let rows = List.map (connection_row tab) (ASSUME (mk_neg goal)::List.concat (List.map CONJUNCTS ths)) in
  let entries = List.mapi (fun n r -> Tuple [Tag "row";Numeral n;r.image]) rows in
  let search engine method_ limit =
    let entry,extra = match method_ with
       | Depth -> "plan:connect",[]
       | Forward fuel -> "plan:tableau",[Numeral fuel] in
    let req = Tuple ([Tag "Request";Tuple entries;Tuple [Numeral 0];Numeral limit] @ extra) in
    Engine.call engine entry req in
  search,connect tab rows ths goal;;

let tactic engine method_ limit ths =
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  W (fun (asl,goal) ->
    let find,accept = connections (List.map snd asl @ ths) goal in
    ACCEPT_TAC (accept (find engine method_ limit)));;
