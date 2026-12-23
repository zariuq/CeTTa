open Hol_lib;;
open Bridge;;

(* A signature interprets the recipe, it grants no theorems. Names in
   the source can denote different HOL constants of different types.
   Parameters and the requested conclusion belong to the caller. *)
type signature_map = {
  objects : (string * term) list;
  operations : (string * term) list;
  laws : (string * (term list -> thm list -> thm)) list
};;
let rec interpret env = function
  | Tag name -> List.assoc name env.objects
  | Tuple (Tag name::xs) ->
      list_mk_comb (List.assoc name env.operations,List.map (interpret env) xs)
  | _ -> failwith "object expression";;
let lemma th args = function
  | [] -> SPECL args th
  | _ -> failwith "unexpected premise";;
let reversed th args parents = SYM (lemma th args parents);;
let equality a b proof =
  if not (aconv (concl proof) (mk_eq(a,b))) then failwith "ill-typed edge";
  proof;;
let reflexivity args parents = match args,parents with
  | [x],[] -> REFL x
  | _ -> failwith "reflexivity";;
let symmetry args parents = match args,parents with
  | [x;y],[p] -> SYM (equality x y p)
  | _ -> failwith "symmetry";;
let transitivity args parents = match args,parents with
  | [x;y;z],[p;q] -> TRANS (equality x y p) (equality y z q)
  | _ -> failwith "transitivity";;
let congruence op args parents =
  let rec apply th xs ps =
    match xs,ps with
    | [],[] -> th
    | a::b::more,p::tail -> apply (MK_COMB (th,equality a b p)) more tail
    | _ -> failwith "congruence arity" in
  apply (REFL op) args parents;;
let replay env goal article =
  match article with
  | Tuple [Tag "Article";Tuple steps;Numeral root] ->
     let ths = Hashtbl.create 32 in
     let parent = function
       | Numeral i -> Hashtbl.find ths i
       | _ -> failwith "parent reference" in
     let read row = function
       | Tuple [Tag "Mm0Row";Numeral i;
                Tuple [Tag "thm";Tag key;Tuple args];Tuple ps] when row=i ->
           let law = List.assoc key env.laws in
           let thm = law (List.map (interpret env) args) (List.map parent ps) in
           Hashtbl.add ths i thm
       | _ -> failwith "expected a theorem application" in
     List.iteri read steps;
     if root+1 <> Hashtbl.length ths then failwith "wrong last row";
     Atp.finish [] goal (Hashtbl.find ths root)
  | _ -> failwith "no application DAG";;
