open Hol_lib;;
open Bridge;;
open Atp;;
open Super;;

let reject f =
  match (try Some (f()) with Failure _ | Invalid_argument _ | Not_found -> None) with
  | None -> ()
  | Some _ -> failwith "accepted an invalid article";;

let runtest e =
  let measure name policy goal prepare search =
    let t = Sys.time() in
    let find,accept = prepare goal in
    let started = Sys.time() in
    let article = search find in
    let checked = Sys.time() in
    let th = accept article in
    let finish = Sys.time() in
    if not (aconv (concl th) goal) then failwith name;
    Printf.printf "SEARCH %s %s %.6f %.6f %.6f\n%!" name policy (started -. t)
      (checked -. started) (finish -. checked);
    article,accept in
  let baseline name premises goal =
    List.iter (fun (what,tactic) ->
      let start = Sys.time() in
      let th = tactic premises goal in
      if hyp th <> [] || not (aconv (concl th) goal) then failwith name;
      Printf.printf "BASELINE %s %s %.6f\n%!" name what (Sys.time() -. start))
      ["leancop",LEANCOP;"nanocop",NANOCOP;"metis",METIS] in
  let cx name rules goal limit =
    measure name "connections" goal (connections rules) (fun f -> f e Depth limit) in
  let sp name rules goal mode =
    let label = match mode with Given _ -> "given" | Chain _ -> "chain" | Tree _ -> "tree" in
    measure name label goal (superposition rules) (fun f -> f e "kbo" "negative" mode) in
  let xs = `MEM (x:A) (APPEND xs ys) ==> MEM x (APPEND ys xs)`
  and un = `(x:A) IN (s UNION t) ==> x IN (t UNION s)`
  and bad = `(x:A) IN (s UNION t) ==> x IN (t INTER s)` in
  let art,accept = cx "member" [MEM_APPEND] xs 10 in
  let _,other = connections [IN_UNION] un in
  let _,wrong = connections [IN_UNION] bad in
  ignore (other art);
  reject (fun () -> wrong art);
  (match art with
   | Tuple [tag;c;Tuple (_::tail)] ->
       reject (fun () -> accept (Tuple [tag;c;Tuple tail]));
       reject (fun () -> accept (Tuple [tag;c;Tuple [Numeral 0]]))
   | _ -> failwith "expected instantiations");
  ignore (measure "member" "nil-connections" xs (connections [MEM_APPEND])
     (fun f -> f e (Forward 500000) 10));
  ignore (sp "member" [MEM_APPEND] xs (Given 35));
  baseline "member" [MEM_APPEND] xs;
  let inter = `(x:A) IN (s INTER t) ==> x IN (t INTER s)` in
  ignore (cx "inter" [IN_INTER] inter 12);
  baseline "inter" [IN_INTER] inter;
  let finite = `FINITE (s:A->bool) /\ FINITE t ==> FINITE (IMAGE (f:A->B) (s UNION t))` in
  let rules = [FINITE_UNION;FINITE_IMAGE] in
  ignore (cx "finite" rules finite 12);
  ignore (sp "finite" rules finite (Chain(9,0)));
  ignore (sp "finite" rules finite (Given 35));
  baseline "finite" rules finite;
  let subset = `(s:A->bool) SUBSET (t UNION (s UNION u))` in
  ignore (cx "subset" [SUBSET_UNION;SUBSET_TRANS] subset 10);
  baseline "subset" [SUBSET_UNION;SUBSET_TRANS] subset;
  let equations = [
    "length",[LENGTH_REVERSE;LENGTH_APPEND],
      `LENGTH (REVERSE (APPEND (xs:A list) ys)) = LENGTH xs + LENGTH ys`,6,2;
    "reverse",[REVERSE_REVERSE;REVERSE_APPEND],
      `REVERSE (APPEND (REVERSE (xs:A list)) (REVERSE ys)) = APPEND ys xs`,6,2;
    "maprev",[MAP_REVERSE;MAP_APPEND;INST_TYPE [`:B`,`:A`] REVERSE_APPEND],
      `REVERSE (MAP (f:A->B) (APPEND xs ys)) = APPEND (MAP f (REVERSE ys)) (MAP f (REVERSE xs))`,10,4] in
  List.iter (fun (name,rs,g,n,q) ->
    let article,check = sp name rs g (Chain(n,q)) in
    (match article with
     | Tuple [Tag "Found";Numeral cost;Numeral price;(Tuple [tag;d;k;root;Tuple rows] as body)] ->
        if cost>n || price>q then failwith "exceeded requested proof budget";
        reject (fun () -> check (Tuple [Tag "Found";Numeral (cost+1);Numeral price;body]));
        reject (fun () -> check (Tuple [tag;d;k;root;Tuple (List.rev rows)]));
        reject (fun () -> check (Tuple [tag;d;k;root;Tuple (List.hd rows::rows)]))
     | _ -> failwith "expected a priced proof");
    ignore (sp name rs g (Tree(n,q)));
    baseline name rs g) equations;
  ignore (sp "itlist" [ITLIST_APPEND]
     `ITLIST (f:A->B->B) (APPEND (APPEND xs ys) zs) b =
          ITLIST f xs (ITLIST f ys (ITLIST f zs b))` (Chain(6,2)));
  ignore (sp "factor" [ASSUME `!x y:A. P x \/ P y`]
     `(P:A->bool) a /\ P b` (Tree(7,0)));
  ignore (sp "eqfactor" [ASSUME `!x y:A. x = a \/ a = y`]
     `(b:A) = a` (Tree(6,1)));
  ignore (sp "conditional" [ASSUME `p \/ (a:A) = b`; ASSUME `(P:A->bool) a`]
     `p \/ P (b:A)` (Chain(7,1)));
  let th = prove(`!x:A. !s t. x IN s UNION t ==> x IN t UNION s`,
      tactic e Depth 10 [IN_UNION]) in
  if hyp th <> [] then failwith "undischarged assumption";
  print_endline "PASS HOL";;
let () = Engine.with_program Sys.argv.(1) Sys.argv.(2) runtest;;
