(* HOL Light's three axioms, after the connectives that they mention. Of HOL Light only the kernel is loaded. *)

let p = mk_var("p",bool_ty) and q = mk_var("q",bool_ty)
and x = mk_var("x",aty) and y = mk_var("y",bty) and x1 = mk_var("x1",aty) and x2 = mk_var("x2",aty);;
let predicate ty = mk_fun_ty ty bool_ty;;
let list_comb f args = List.fold_left (fun f a -> mk_comb(f,a)) f args;;
let define name tm = new_basic_definition(mk_eq(mk_var(name,type_of tm),tm));;

let _ = define "T" (let i = mk_abs(p,p) in mk_eq(i,i));;
let t = mk_const("T",[]);;
let _ = define "/\\" (let f = mk_var("f",mk_fun_ty bool_ty (predicate bool_ty)) in
  mk_abs(p,mk_abs(q,mk_eq(mk_abs(f,list_comb f [p;q]),mk_abs(f,list_comb f [t;t])))));;
let conj a b = list_comb (mk_const("/\\",[])) [a;b];;
let _ = define "==>" (mk_abs(p,mk_abs(q,mk_eq(conj p q,p))));;
let imp a b = list_comb (mk_const("==>",[])) [a;b];;
let _ = define "!" (let P = mk_var("P",predicate aty) in mk_abs(P,mk_eq(P,mk_abs(x,t))));;
let forall v b = mk_comb(mk_const("!",[type_of v,aty]),mk_abs(v,b));;
let _ = define "?" (let P = mk_var("P",predicate aty) in
  mk_abs(P,forall q (imp (forall x (imp (mk_comb(P,x)) q)) q)));;
let exists v b = mk_comb(mk_const("?",[type_of v,aty]),mk_abs(v,b));;
let _ = define "F" (forall p p);;
let _ = define "~" (mk_abs(p,imp p (mk_const("F",[]))));;
let f = mk_var("f",mk_fun_ty aty bty);;
let _ = define "ONE_ONE"
  (mk_abs(f,forall x1 (forall x2 (imp (mk_eq(mk_comb(f,x1),mk_comb(f,x2))) (mk_eq(x1,x2))))));;
let _ = define "ONTO" (mk_abs(f,forall y (exists x (mk_eq(y,mk_comb(f,x))))));;

let ETA_AX = let t = mk_var("t",type_of f) in new_axiom(forall t (mk_eq(mk_abs(x,mk_comb(t,x)),t)));;

new_constant("@",mk_fun_ty (predicate aty) aty);;
let SELECT_AX = let P = mk_var("P",predicate aty) in
  new_axiom(forall P (forall x (imp (mk_comb(P,x)) (mk_comb(P,mk_comb(mk_const("@",[]),P))))));;

new_type("ind",0);;
let INFINITY_AX = let ind = mk_type("ind",[]) in let f = mk_var("f",mk_fun_ty ind ind) in
  let at name = mk_comb(mk_const(name,[ind,aty;ind,bty]),f) in
  new_axiom(exists f (conj (at "ONE_ONE") (mk_comb(mk_const("~",[]),at "ONTO"))));;

List.iter (fun (name,th) -> record_name name th)
 ["ETA_AX",ETA_AX; "SELECT_AX",SELECT_AX; "INFINITY_AX",INFINITY_AX];;
