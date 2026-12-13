(* Read scoped syntax through the stock Dedukti parser. This test client
   emits a document of the authored theory. Every judgment about its entries
   is left to the theory, including name lookup and rule admission. *)
open Kernel
open Parsers

let quote s =
  if String.exists (fun c -> Char.code c < 32) s then
    failwith "control character in a source identifier";
  Yojson.Basic.to_string (`String s)

let form tag fields = "(" ^ String.concat " " (quote tag :: fields) ^ ")"
let unit tag = form tag []
let name x = "((Free \"Name\") " ^ quote x ^ ")"
let id x = name (Basic.string_of_ident x)
let md m = name (Basic.string_of_mident m)
let key k = form "KeyOf" [md (Basic.md k); id (Basic.id k)]
let app f x = form "App" [f; x]
let optional f = function None -> unit "None" | Some t -> form "Some" [f t]
let access = function Signature.Public -> unit "Public" | Signature.Private -> unit "Private"

(* A source index belongs to a local binder or to the rule telescope. *)
let index locals vars i =
  if i < List.length locals then List.nth locals i
  else form "PVar" [List.nth vars (i - List.length locals)]

let binder locals x body =
  let written = Basic.string_of_ident x in
  let letter = function 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false in
  let valid c = letter c || c = '_' || ('0' <= c && c <= '9') in
  let base =
    if written <> "" && letter written.[0] && String.for_all valid written
    then written else "v" in
  let rec unique x = if List.mem x locals then unique (x ^ "_") else x in
  let x = unique base in
  "(" ^ x ^ ". " ^ body (x :: locals) ^ ")"

let rec term vars locals t =
  let read = term vars locals in
  match t with
  | Term.Type _ -> form "Srt" [unit "Type"]
  | Term.Kind -> form "Srt" [unit "Kind"]
  | Term.DB (_, _, i) -> index locals vars i
  | Term.Const (_, k) -> form "Const" [key k]
  | Term.App (f, x, xs) -> List.fold_left (fun f a -> app f (read a)) (read f) (x :: xs)
  | Term.Lam (_, x, Some a, b) ->
      form "Lam" [read a; binder locals x (fun more -> term vars more b)]
  | Term.Lam (_, x, None, b) -> form "ULam" [binder locals x (fun more -> term vars more b)]
  | Term.Pi (_, x, a, b) -> form "Pi" [read a; binder locals x (fun more -> term vars more b)]

let rec pattern vars locals p =
  let apply f args = List.fold_left (fun g a -> app g (pattern vars locals a)) f args in
  match p with
  | Rule.Var (_, _, i, args) -> apply (index locals vars i) args
  | Rule.Pattern (_, k, args) -> apply (form "Const" [key k]) args
  | Rule.Lambda (_, x, p) -> form "PatLam" [binder locals x (fun more -> pattern vars more p)]
  | Rule.Brackets _ -> failwith "bracket constraints are outside this presentation"

let rule r =
  let vars = List.map (fun (_, x, _) -> id x) r.Rule.ctx in
  let rec telescope names ctx = match names, ctx with
    | [], [] -> unit "NoAnnotations"
    | x :: xs, (_, _, a) :: rest ->
        form "Annotate" [x; optional (term xs []) a; telescope xs rest]
    | _ -> failwith "rule telescope mismatch" in
  match r.Rule.pat with
  | Rule.Pattern (_, k, args) ->
      let cons p ps = form "Cons" [pattern vars [] p; ps] in
      form "Rewrite" [telescope vars r.Rule.ctx; key k;
                      List.fold_right cons args (unit "Nil"); term vars [] r.Rule.rhs]
  | _ -> failwith "expected a constant at the head of a rule"

let command entry =
  let read = term [] [] in
  match entry with
  | Entry.Decl (_, n, vis, kind, a) ->
      let status = match kind with
        | Signature.Static -> "Static"
        | Signature.Definable Term.Free -> "Definable"
        | Signature.Injective -> "Injective"
        | _ -> failwith "unsupported symbol algebra" in
      form "Declare" [id n; unit status; access vis; read a]
  | Entry.Def (_, n, vis, opaque, a, t) ->
      form "Define" [id n; unit (if opaque then "Opaque" else "Definable");
                     access vis; optional read a; read t]
  | Entry.Rules (_, rs) ->
      let cons r xs = form "MoreRules" [rule r; xs] in
      form "RuleGroup" [List.fold_right cons rs (unit "NoRules")]
  | Entry.Require (_, m) -> form "Import" [md m]
  | Entry.Check (_, true, false, Entry.HasType (t, a)) -> form "AssertType" [read t; read a]
  | Entry.Check (_, true, fail, Entry.Convert (t, u)) ->
      form "AssertEquality" [read t; read u; unit (if fail then "No" else "Yes")]
  | Entry.Infer (_, _, t) -> form "InferType" [read t]
  | _ -> failwith "unsupported Dedukti command"

let document path =
  let input = Parser.input_from_file path in
  let m = md (Parser.md_of_input input) in
  let entries = Fun.protect ~finally:(fun () -> Parser.close input) (fun () -> Parser.parse input) in
  List.iter (fun entry -> Printf.printf "%s\t%s\n" m (command entry)) entries

let () = Array.iteri (fun i path -> if i > 0 then document path) Sys.argv
