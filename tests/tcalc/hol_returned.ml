(* The stock kernel independently replays the reconstructed primitive
   requests and compares the resulting theorem with the source proof. *)
let require_holr name =
  match Tierzero_bridge.replay_holr_file (name ^ ".holr") with
  | Ok data -> List.map dest_thm data.Tierzero_bridge.emitted
  | Error error -> failwith (name ^ " " ^ Tierzero_bridge.string_of_error error);;

let refuse_holr name =
  match Tierzero_bridge.replay_holr_file (name ^ ".holr") with
  | Error _ -> ()
  | Ok _ -> failwith ("unexpected acceptance of " ^ name);;

let () =
  if require_holr "returned" <> [dest_thm BINDER_PUBLICATION] then
    failwith "different final sequent";
  refuse_holr "wrong";
  for i = 1 to Array.length Sys.argv - 1 do
    let name = Sys.argv.(i) in
    if String.sub name 0 4 = "pos_" then begin
      if require_holr name <> require_holr (name ^ "-returned") then
        failwith ("different emitted sequents for " ^ name)
    end else refuse_holr name
  done;
  print_endline "HOL Light checked the returned theorem and record streams";;
