(* The theorems of the small record. Of HOL Light only the kernel is loaded. *)

let p = mk_var("p",bool_ty) and q = mk_var("q",bool_ty)
and x = mk_var("x",aty) and r = mk_var("r",aty) and f = mk_var("f",mk_fun_ty aty bty);;

let define name tm = new_basic_definition(mk_eq(mk_var(name,type_of tm),tm));;

let sides th = match concl th with Comb(Comb(e,l),r) -> e,l,r | _ -> failwith "sides";;

let SYM th = let e,l,_ = sides th in EQ_MP (MK_COMB(MK_COMB(REFL e,th),REFL l)) (REFL l);;

let AP_THM th tm = MK_COMB(th,REFL tm);;

let BETA_CONV tm = match tm with
    Comb(Abs(v,_) as f,a) -> INST [a,v] (BETA (mk_comb(f,v)))
  | _ -> failwith "BETA_CONV";;

(* a definition, and what rests on it *)

let T_DEF = define "T" (let i = mk_abs(p,p) in mk_eq(i,i));;
let T = mk_const("T",[]);;
let TRUTH = EQ_MP (SYM T_DEF) (REFL (mk_abs(p,p)));;

(* with a hypothesis, with two, and with those of a proof that are gone at its end *)

let EQT_INTRO = DEDUCT_ANTISYM_RULE (ASSUME p) TRUTH;;
let BOTH = TRANS EQT_INTRO (SYM (INST [q,p] EQT_INTRO));;
let EQ_T = DEDUCT_ANTISYM_RULE EQT_INTRO (EQ_MP (SYM (ASSUME (mk_eq(p,T)))) TRUTH);;

(* for any type, at one type, and an equation of functions *)

let I_DEF = define "I" (mk_abs(x,x));;
let I_THM = TRANS (AP_THM I_DEF x) (BETA (mk_comb(mk_abs(x,x),x)));;
let I_T = INST [T,mk_var("x",bool_ty)] (INST_TYPE [bool_ty,aty] I_THM);;
let I_ABS = ABS x I_THM;;

(* a proof with a variable and a type variable that its statement does not have *)

let TRUTH_AGAIN = EQ_MP (DEDUCT_ANTISYM_RULE (REFL x) TRUTH) (REFL x);;

(* an axiom, after the connective in it *)

let FORALL_DEF = define "!" (let P = mk_var("P",mk_fun_ty aty bool_ty) in mk_abs(P,mk_eq(P,mk_abs(x,T))));;

let SPEC a th = match concl th with
    Comb(_,(Abs(v,_) as P)) ->
      let unfolded = AP_THM (INST_TYPE [type_of v,aty] FORALL_DEF) P in
      let _,_,rhs = sides unfolded in
      let th1 = AP_THM (EQ_MP (TRANS unfolded (BETA_CONV rhs)) th) a in
      let _,l,r = sides th1 in
      EQ_MP (SYM (TRANS (SYM (BETA_CONV l)) (TRANS th1 (BETA_CONV r)))) TRUTH
  | _ -> failwith "SPEC";;

let ETA_AX = let t = mk_var("t",type_of f) in
  new_axiom(mk_comb(mk_const("!",[type_of t,aty]),mk_abs(t,mk_eq(mk_abs(x,mk_comb(t,x)),t))));;
let ETA = SPEC f ETA_AX;;
let I_ETA = INST [mk_const("I",[]),mk_var("f",mk_fun_ty aty aty)] (INST_TYPE [aty,bty] ETA);;

(* a type with one value, and for any type a type with the same values *)

let one_ABS_REP,one_REP_ABS =
  new_basic_type_definition "one" ("one_ABS","one_REP") (EQ_MP (SYM (BETA_CONV (mk_comb(mk_abs(p,p),T)))) TRUTH);;
let copy_ABS_REP,copy_REP_ABS =
  new_basic_type_definition "copy" ("copy_ABS","copy_REP") (EQ_MP (SYM (BETA (mk_comb(mk_abs(x,T),x)))) TRUTH);;
let COPY = EQ_MP copy_REP_ABS (EQ_MP (SYM (BETA_CONV (mk_comb(mk_abs(x,T),r)))) TRUTH);;

(* a binder whose variable occurs before a free one, and one below another *)

let CONSTANT = ABS x (REFL r);;
let CONSTANTS = ABS r (ABS x (REFL r));;

(* a type that starts from a definition, and one that starts from an axiom *)

let K_DEF = define "K" (mk_abs(x,mk_abs(p,x)));;
let first_ABS_REP,_ = new_basic_type_definition "first" ("first_ABS","first_REP") K_DEF;;
let all_ABS_REP,_ = new_basic_type_definition "all" ("all_ABS","all_REP") ETA_AX;;

List.iter (fun (name,th) -> record_name name th)
 ["T_DEF",T_DEF; "TRUTH",TRUTH; "EQT_INTRO",EQT_INTRO; "BOTH",BOTH; "EQ_T",EQ_T; "I_THM",I_THM; "I_T",I_T;
  "I_ABS",I_ABS; "TRUTH_AGAIN",TRUTH_AGAIN; "ETA",ETA; "I_ETA",I_ETA; "one_ABS_REP",one_ABS_REP; "COPY",COPY; "CONSTANT",CONSTANT; "CONSTANTS",CONSTANTS;
  "first_ABS_REP",first_ABS_REP; "all_ABS_REP",all_ABS_REP];;
