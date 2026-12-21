type data = Numeral of int | Tag of string | Unknown of int | Tuple of data list | Text of string

module Engine : sig
  type t
  val with_program : string -> string -> (t -> 'a) -> 'a
  val call : t -> string -> data -> data
end = struct
  type t
  type atom
  type view = Number of int | Symbol of string | Children of atom array | Literal of string

  external start : string -> string -> t = "proof_open"
  external close : t -> unit = "proof_close"
  external release : atom -> unit = "proof_release"
  external number : t -> int -> int -> atom = "proof_build"
  external symbol : t -> int -> string -> atom = "proof_build"
  external string : t -> int -> string -> atom = "proof_build"
  external variable : t -> int -> unit -> atom = "proof_build"
  external node : t -> int -> atom array -> atom = "proof_build"
  external invoke : t -> string -> atom -> atom = "proof_call"
  external view : atom -> view = "proof_view"

  let with_program root file f =
    let e = start root file in Fun.protect ~finally:(fun () -> close e) (fun () -> f e)

  let call e name request =
    let cache = Hashtbl.create 128 in
    let rec make x =
      match Hashtbl.find_opt cache x with
      | Some v -> v
      | None ->
        let v = match x with
          | Numeral n -> number e 0 n
          | Tag s -> symbol e 1 s
          | Text s -> string e 4 s
          | Unknown _ -> variable e 2 ()
          | Tuple xs -> node e 3 (Array.of_list (List.map make xs)) in
        Hashtbl.add cache x v; v
    in
    let rec read v =
      Fun.protect ~finally:(fun () -> release v) (fun () ->
        match view v with
        | Number n -> Numeral n
        | Symbol s -> Tag s
        | Literal s -> Text s
        | Children a -> Tuple (Array.to_list (Array.map read a)))
    in
    Fun.protect ~finally:(fun () -> Hashtbl.iter (fun _ -> release) cache)
      (fun () -> read (invoke e name (make request)))
end
