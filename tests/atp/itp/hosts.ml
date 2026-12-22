open Hol_lib;;
open Bridge;;
open Interpret;;

let signature objects add mul acomm aassoc mcomm massoc distrib =
  let operations = ["add",add;"mul",mul] in
  let laws = ["atpRefl",reflexivity;"atpSym",symmetry;"atpTrans",transitivity;
    "atpMul",congruence mul;"atpAdd",congruence add;
    "export_addass",aassoc;"export_mulass",massoc;
    "export_addcom",lemma acomm;"export_mulcom",lemma mcomm;
    "export_muladd",lemma distrib] in
  {objects=objects;operations=operations;laws=laws};;
let numbers =
   signature ["X",`m:num`;"Y",`n:num`;"Z",`p:num`] `(+):num->num->num` `( * ):num->num->num`
   ADD_SYM (reversed ADD_ASSOC) MULT_SYM (reversed MULT_ASSOC) LEFT_ADD_DISTRIB;;
let sets =
   signature ["X",`s:A->bool`;"Y",`t:A->bool`;"Z",`u:A->bool`]
   `(UNION):(A->bool)->(A->bool)->A->bool` `(INTER):(A->bool)->(A->bool)->A->bool`
   UNION_COMM (lemma UNION_ASSOC) INTER_COMM (lemma INTER_ASSOC) UNION_OVER_INTER;;
let dual =
   signature sets.objects (List.assoc "mul" sets.operations) (List.assoc "add" sets.operations)
   INTER_COMM (lemma INTER_ASSOC) UNION_COMM (lemma UNION_ASSOC) INTER_OVER_UNION;;
let cases = [
   "mullass", `m * (n * p) = n * (m * p)`,
     `s INTER (t INTER u) = t INTER (s INTER u):A->bool`,
     `s UNION (t UNION u) = t UNION (s UNION u):A->bool`;
   "mulrass", `(m * n) * p = (m * p) * n`,
     `(s INTER t) INTER u = (s INTER u) INTER t:A->bool`,
     `(s UNION t) UNION u = (s UNION u) UNION t:A->bool`;
   "addlass", `m + (n + p) = n + (m + p)`,
     `s UNION (t UNION u) = t UNION (s UNION u):A->bool`,
     `s INTER (t INTER u) = t INTER (s INTER u):A->bool`;
   "addrass", `(m + n) + p = (m + p) + n`,
     `(s UNION t) UNION u = (s UNION u) UNION t:A->bool`,
     `(s INTER t) INTER u = (s INTER u) INTER t:A->bool`;
   "addmul", `(m + n) * p = (m * p) + (n * p)`,
     `(s UNION t) INTER u = (s INTER u) UNION (t INTER u):A->bool`,
     `(s INTER t) UNION u = (s UNION u) INTER (t UNION u):A->bool`
];;
let require_rejection f =
  match (try Some(f()) with Failure _ | Invalid_argument _ | Not_found -> None) with
  | None -> ()
  | Some _ -> failwith "bad interpretation accepted";;
let run e =
   List.iter (fun (key,a,b,c) ->
     Gc.full_major();
     let start = Sys.time() in
     let bundle = Engine.call e "cross:host" (Tag key) in
     let elapsed = Sys.time() -. start in
     match bundle with
     | Tuple [Tag "Transfer";Numeral _;Numeral _;Numeral _;Numeral _;Numeral _;dag;_] ->
        let now = Sys.time() in
        let results = List.map (fun (env,goal) ->
            GENL (List.map snd env.objects) (replay env goal dag))
            [numbers,a;sets,b;dual,c] in
        let cost = Sys.time() -. now in
        List.iter (fun th -> print_endline ("HOL "^string_of_thm th)) results;
        require_rejection (fun () -> replay sets (mk_neg b) dag);
        require_rejection (fun () -> replay {dual with laws=[]} c dag);
        Printf.printf "BUNDLE %s %.6f %.6f %s\n%!" key elapsed cost (Atp.show bundle)
     | _ -> failwith ("bad transfer result for "^key)) cases;;
let () = Engine.with_program Sys.argv.(1) Sys.argv.(2) run;;
