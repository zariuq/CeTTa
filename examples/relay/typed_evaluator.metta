; Intrinsically typed evaluator, capture-avoiding renaming and substitution,
; and intensional logical-relations soundness for Godel's System T
; (naturals, booleans, products, higher-order functions, primitive recursion).
;
; All syntax, typing, semantics, and soundness theorems use Relay's native
; dependent declarations and existing standard library modules.
;
; Run: ./cetta --quiet --lang relay examples/relay/typed_evaluator.metta

!(import! &self lists (List nil cons))
!(import! &self identity (cong sym trans))
!(import! &self empty (Void))
!(import-as! &self numerals nat)
!(import-as! &self mathematics math)

; ============================================================================
; 1. Object Types, Inductive Booleans, Semantic Domains, and Environments
; ============================================================================

; Built-in Bool lives in Sort 0 without an Inductive eliminator, so branching
; inside dependent definitions uses a two-constructor inductive Bit family.
(: Bit (Inductive 0 (Sort 0)
  (Constructors
    (bf Bit)
    (bt Bit))))

(: Ty (Inductive 0 (Sort 0)
  (Constructors
    (tNat Ty)
    (tBool Ty)
    (tProd (Pi A Ty (Pi B Ty Ty)))
    (tArr (Pi A Ty (Pi B Ty Ty))))))

; Tagless semantic interpretation of object types by large elimination.
(: Val (Definition (Pi A Ty (Sort 0))
  (fn A
    (IndG Ty (Params) (fn T Ty (Sort 0))
      (Cases
        (Case tNat Nat)
        (Case tBool Bit)
        (Case tProd (fn L (fn R (fn ihL (fn ihR (Sigma x ihL ihR))))))
        (Case tArr (fn L (fn R (fn ihL (fn ihR (Pi x ihL ihR)))))))
      (Indices) A))))

; Typed environments indexed by context G : List Ty.
(: Env (Definition (Pi G (List Ty) (Sort 0))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Sort 0))
      (Cases
        (Case nil Unit)
        (Case cons (fn A (fn rest (fn ih (Sigma v (Ref Val A) ih))))))
      (Indices) G))))

; ============================================================================
; 2. Intrinsically Typed Variables, Terms, Lookup, and Total Evaluator
; ============================================================================

(: Var (Inductive 0 (Pi G (List Ty) (Pi A Ty (Sort 0)))
  (Constructors
    (vz (Pi G (List Ty) (Pi A Ty (Var (cons Ty A G) A))))
    (vs (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi v (Var G A) (Var (cons Ty B G) A)))))))))

(: lookup (Definition
  (Pi G (List Ty) (Pi A Ty (Pi v (Var G A) (Pi env (Ref Env G) (Ref Val A)))))
  (fn G (fn A (fn v
    (IndG Var (Params)
      (fn ctx (List Ty) (fn T Ty (fn x (Var ctx T) (Pi env (Ref Env ctx) (Ref Val T)))))
      (Cases
        (Case vz (fn ctx (fn T (fn env (Fst env)))))
        (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn env (App ih (Snd env))))))))))
      (Indices G A) v))))))

(: Term (Inductive 0 (Pi G (List Ty) (Pi A Ty (Sort 0)))
  (Constructors
    (tvar (Pi G (List Ty) (Pi A Ty (Pi v (Var G A) (Term G A)))))
    (tlam (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi body (Term (cons Ty A G) B) (Term G (tArr A B)))))))
    (tapp (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi f (Term G (tArr A B)) (Pi a (Term G A) (Term G B)))))))
    (tzero (Pi G (List Ty) (Term G tNat)))
    (tsucc (Pi G (List Ty) (Pi n (Term G tNat) (Term G tNat))))
    (tnatrec (Pi G (List Ty) (Pi A Ty
               (Pi z (Term G A)
                 (Pi s (Term G (tArr tNat (tArr A A)))
                   (Pi n (Term G tNat) (Term G A)))))))
    (tfalse (Pi G (List Ty) (Term G tBool)))
    (ttrue (Pi G (List Ty) (Term G tBool)))
    (tif (Pi G (List Ty) (Pi A Ty
           (Pi c (Term G tBool) (Pi th (Term G A) (Pi el (Term G A) (Term G A)))))))
    (tpair (Pi G (List Ty) (Pi A Ty (Pi B Ty
             (Pi l (Term G A) (Pi r (Term G B) (Term G (tProd A B))))))))
    (tfst (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi p (Term G (tProd A B)) (Term G A))))))
    (tsnd (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi p (Term G (tProd A B)) (Term G B)))))))))

(: natrec-val (Definition
  (Pi A Ty (Pi z (Ref Val A) (Pi s (Pi k Nat (Pi acc (Ref Val A) (Ref Val A))) (Pi n Nat (Ref Val A)))))
  (fn A (fn z (fn s (fn n
    (IndG Nat (Params) (fn k Nat (Ref Val A))
      (Cases
        (Case zero z)
        (Case succ (fn k (fn acc (App (App s k) acc)))))
      (Indices) n)))))))

(: if-val (Definition
  (Pi A Ty (Pi c Bit (Pi th (Ref Val A) (Pi el (Ref Val A) (Ref Val A)))))
  (fn A (fn c (fn th (fn el
    (IndG Bit (Params) (fn b Bit (Ref Val A))
      (Cases
        (Case bf el)
        (Case bt th))
      (Indices) c)))))))

(: eval (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi env (Ref Env G) (Ref Val A)))))
  (fn G (fn A (fn t
    (IndG Term (Params)
      (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T) (Pi env (Ref Env ctx) (Ref Val T)))))
      (Cases
        (Case tvar (fn ctx (fn T (fn v (fn env (Ref lookup ctx T v env))))))
        (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn env (fn arg (App ih (Pair arg env))))))))))
        (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn env (App (App ihf env) (App iha env)))))))))))
        (Case tzero (fn ctx (fn env zero)))
        (Case tsucc (fn ctx (fn n (fn ihn (fn env (succ (App ihn env)))))))
        (Case tnatrec (fn ctx (fn T (fn z (fn s (fn n (fn ihz (fn ihs (fn ihn (fn env
          (Ref natrec-val T (App ihz env) (App ihs env) (App ihn env))))))))))))
        (Case tfalse (fn ctx (fn env bf)))
        (Case ttrue (fn ctx (fn env bt)))
        (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn env
          (Ref if-val T (App ihc env) (App iht env) (App ihe env))))))))))))
        (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r (fn ihl (fn ihr (fn env (Pair (App ihl env) (App ihr env)))))))))))
        (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Fst (App ihp env)))))))))
        (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn env (Snd (App ihp env))))))))))
      (Indices G A) t))))))

; ============================================================================
; 3. Capture-Avoiding Renaming and Substitution (Type-Preserving by Construction)
; ============================================================================

(: Ren (Definition (Pi G (List Ty) (Pi D (List Ty) (Sort 0)))
  (fn G (fn D (Pi X Ty (Pi v (Var G X) (Var D X)))))))

(: idRen (Definition (Pi G (List Ty) (Ref Ren G G))
  (fn G (fn X (fn v v)))))

(: wkRen (Definition (Pi G (List Ty) (Pi B Ty (Ref Ren G (cons Ty B G))))
  (fn G (fn B (fn X (fn v (vs G X B v)))))))

; Large elimination on context shape avoids index-inversion axioms when
; lifting renamings and substitutions under binders.
(: LiftRenRes (Definition (Pi G (List Ty) (Pi X Ty (Sort 0)))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Sort 0)))
      (Cases
        (Case nil (fn X Unit))
        (Case cons (fn A (fn rest (fn ih (fn X
          (Pi D (List Ty) (Pi r (Ref Ren rest D) (Var (cons Ty A D) X)))))))))
      (Indices) G))))

(: liftRen (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi A Ty (Pi r (Ref Ren G D) (Ref Ren (cons Ty A G) (cons Ty A D))))))
  (fn G (fn D (fn A (fn r (fn X (fn v
    (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn x (Var ctx T) (Ref LiftRenRes ctx T))))
        (Cases
          (Case vz (fn ctx (fn T (fn D0 (fn r0 (vz D0 T))))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn D0 (fn r0 (vs D0 T B (App (App r0 T) tail)))))))))))
        (Indices (cons Ty A G) X) v)
      D) r)))))))))

(: ren (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi D (List Ty) (Pi r (Ref Ren G D) (Term D A))))))
  (fn G (fn A (fn t
    (IndG Term (Params)
      (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T) (Pi D (List Ty) (Pi r (Ref Ren ctx D) (Term D T))))))
      (Cases
        (Case tvar (fn ctx (fn T (fn v (fn D (fn r (tvar D T (App (App r T) v))))))))
        (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn D (fn r
          (tlam D A0 B0 (App (App ih (cons Ty A0 D)) (Ref liftRen ctx D A0 r)))))))))))
        (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn D (fn r
          (tapp D A0 B0 (App (App ihf D) r) (App (App iha D) r))))))))))))
        (Case tzero (fn ctx (fn D (fn r (tzero D)))))
        (Case tsucc (fn ctx (fn n (fn ihn (fn D (fn r (tsucc D (App (App ihn D) r))))))))
        (Case tnatrec (fn ctx (fn T (fn z (fn s (fn n (fn ihz (fn ihs (fn ihn (fn D (fn r
          (tnatrec D T (App (App ihz D) r) (App (App ihs D) r) (App (App ihn D) r)))))))))))))
        (Case tfalse (fn ctx (fn D (fn r (tfalse D)))))
        (Case ttrue (fn ctx (fn D (fn r (ttrue D)))))
        (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn D (fn r
          (tif D T (App (App ihc D) r) (App (App iht D) r) (App (App ihe D) r)))))))))))))
        (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r0 (fn ihl (fn ihr (fn D (fn r
          (tpair D A0 B0 (App (App ihl D) r) (App (App ihr D) r))))))))))))
        (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn r
          (tfst D A0 B0 (App (App ihp D) r))))))))))
        (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn r
          (tsnd D A0 B0 (App (App ihp D) r)))))))))))
      (Indices G A) t))))))

(: Sub (Definition (Pi G (List Ty) (Pi D (List Ty) (Sort 0)))
  (fn G (fn D (Pi X Ty (Pi v (Var G X) (Term D X)))))))

(: LiftSubRes (Definition (Pi G (List Ty) (Pi X Ty (Sort 0)))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Sort 0)))
      (Cases
        (Case nil (fn X Unit))
        (Case cons (fn A (fn rest (fn ih (fn X
          (Pi D (List Ty) (Pi s (Ref Sub rest D) (Term (cons Ty A D) X)))))))))
      (Indices) G))))

(: liftSub (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi A Ty (Pi s (Ref Sub G D) (Ref Sub (cons Ty A G) (cons Ty A D))))))
  (fn G (fn D (fn A (fn s (fn X (fn v
    (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn x (Var ctx T) (Ref LiftSubRes ctx T))))
        (Cases
          (Case vz (fn ctx (fn T (fn D0 (fn s0 (tvar (cons Ty T D0) T (vz D0 T)))))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn D0 (fn s0
            (Ref ren D0 T (App (App s0 T) tail) (cons Ty B D0) (Ref wkRen D0 B)))))))))))
        (Indices (cons Ty A G) X) v)
      D) s)))))))))

(: sub (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi D (List Ty) (Pi s (Ref Sub G D) (Term D A))))))
  (fn G (fn A (fn t
    (IndG Term (Params)
      (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T) (Pi D (List Ty) (Pi s (Ref Sub ctx D) (Term D T))))))
      (Cases
        (Case tvar (fn ctx (fn T (fn v (fn D (fn s (App (App s T) v)))))))
        (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn D (fn s
          (tlam D A0 B0 (App (App ih (cons Ty A0 D)) (Ref liftSub ctx D A0 s)))))))))))
        (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn D (fn s
          (tapp D A0 B0 (App (App ihf D) s) (App (App iha D) s))))))))))))
        (Case tzero (fn ctx (fn D (fn s (tzero D)))))
        (Case tsucc (fn ctx (fn n (fn ihn (fn D (fn s (tsucc D (App (App ihn D) s))))))))
        (Case tnatrec (fn ctx (fn T (fn z (fn st (fn n (fn ihz (fn ihs (fn ihn (fn D (fn s
          (tnatrec D T (App (App ihz D) s) (App (App ihs D) s) (App (App ihn D) s)))))))))))))
        (Case tfalse (fn ctx (fn D (fn s (tfalse D)))))
        (Case ttrue (fn ctx (fn D (fn s (ttrue D)))))
        (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn D (fn s
          (tif D T (App (App ihc D) s) (App (App iht D) s) (App (App ihe D) s)))))))))))))
        (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r0 (fn ihl (fn ihr (fn D (fn s
          (tpair D A0 B0 (App (App ihl D) s) (App (App ihr D) s))))))))))))
        (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn s
          (tfst D A0 B0 (App (App ihp D) s))))))))))
        (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn s
          (tsnd D A0 B0 (App (App ihp D) s)))))))))))
      (Indices G A) t))))))

(: SingleSubRes (Definition (Pi G (List Ty) (Pi X Ty (Sort 0)))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Sort 0)))
      (Cases
        (Case nil (fn X Unit))
        (Case cons (fn A (fn rest (fn ih (fn X
          (Pi arg (Term rest A) (Term rest X))))))))
      (Indices) G))))

(: singleSub (Definition
  (Pi G (List Ty) (Pi A Ty (Pi arg (Term G A) (Ref Sub (cons Ty A G) G))))
  (fn G (fn A (fn arg (fn X (fn v
    (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn x (Var ctx T) (Ref SingleSubRes ctx T))))
        (Cases
          (Case vz (fn ctx (fn T (fn u u))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn u (tvar ctx T tail)))))))))
        (Indices (cons Ty A G) X) v)
      arg))))))))

(: sub1 (Definition
  (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi body (Term (cons Ty A G) B) (Pi arg (Term G A) (Term G B))))))
  (fn G (fn A (fn B (fn body (fn arg (Ref sub (cons Ty A G) B body G (Ref singleSub G A arg)))))))))

; ============================================================================
; 4. Intensional Logical Relations and Soundness Metatheory (Axiom-Free)
; ============================================================================

; Type-indexed logical equivalence (PER) on semantic values: identity at base
; types, componentwise on pairs, relational extensionality on functions.
(: ValEq (Definition (Pi A Ty (Pi x (Ref Val A) (Pi y (Ref Val A) (Sort 0))))
  (fn A
    (IndG Ty (Params) (fn T Ty (Pi x (Ref Val T) (Pi y (Ref Val T) (Sort 0))))
      (Cases
        (Case tNat (fn x (fn y (Id Nat x y))))
        (Case tBool (fn x (fn y (Id Bit x y))))
        (Case tProd (fn L (fn R (fn ihL (fn ihR (fn x (fn y
          (Sigma h1 (App (App ihL (Fst x)) (Fst y))
                    (App (App ihR (Snd x)) (Snd y))))))))))
        (Case tArr (fn L (fn R (fn ihL (fn ihR (fn f (fn g
          (Pi x (Ref Val L) (Pi y (Ref Val L)
            (Pi hx (App (App ihL x) y)
              (App (App ihR (App f x)) (App g y)))))))))))))
      (Indices) A))))

(: valEq-sym (Definition
  (Pi A Ty (Pi x (Ref Val A) (Pi y (Ref Val A) (Pi h (Ref ValEq A x y) (Ref ValEq A y x)))))
  (fn A
    (IndG Ty (Params)
      (fn T Ty (Pi x (Ref Val T) (Pi y (Ref Val T) (Pi h (Ref ValEq T x y) (Ref ValEq T y x)))))
      (Cases
        (Case tNat (fn x (fn y (fn h (Ref sym Nat x y h)))))
        (Case tBool (fn x (fn y (fn h (Ref sym Bit x y h)))))
        (Case tProd (fn L (fn R (fn ihL (fn ihR (fn x (fn y (fn h
          (Pair (App (App (App ihL (Fst x)) (Fst y)) (Fst h))
                (App (App (App ihR (Snd x)) (Snd y)) (Snd h)))))))))))
        (Case tArr (fn L (fn R (fn ihL (fn ihR (fn f (fn g (fn h (fn x (fn y (fn hxy
          (App (App (App ihR (App f y)) (App g x))
            (App (App (App h y) x) (App (App (App ihL x) y) hxy)))))))))))))))
      (Indices) A))))

(: valEq-trans (Definition
  (Pi A Ty (Pi x (Ref Val A) (Pi y (Ref Val A) (Pi z (Ref Val A)
    (Pi h1 (Ref ValEq A x y) (Pi h2 (Ref ValEq A y z) (Ref ValEq A x z)))))))
  (fn A
    (IndG Ty (Params)
      (fn T Ty (Pi x (Ref Val T) (Pi y (Ref Val T) (Pi z (Ref Val T)
        (Pi h1 (Ref ValEq T x y) (Pi h2 (Ref ValEq T y z) (Ref ValEq T x z)))))))
      (Cases
        (Case tNat (fn x (fn y (fn z (fn h1 (fn h2 (Ref trans Nat x y z h1 h2)))))))
        (Case tBool (fn x (fn y (fn z (fn h1 (fn h2 (Ref trans Bit x y z h1 h2)))))))
        (Case tProd (fn L (fn R (fn ihL (fn ihR (fn x (fn y (fn z (fn h1 (fn h2
          (Pair (App (App (App (App (App ihL (Fst x)) (Fst y)) (Fst z)) (Fst h1)) (Fst h2))
                (App (App (App (App (App ihR (Snd x)) (Snd y)) (Snd z)) (Snd h1)) (Snd h2)))))))))))))
        (Case tArr (fn L (fn R (fn ihL (fn ihR (fn f (fn g (fn h (fn h1 (fn h2 (fn a (fn b (fn hab
          (App (App (App (App (App ihR (App f a)) (App g a)) (App h b))
            (App (App (App h1 a) a)
              (App (App (App (App (App ihL a) b) a) hab) (Ref valEq-sym L a b hab))))
            (App (App (App h2 a) b) hab))))))))))))))))
      (Indices) A))))

(: natrec-val-eq (Definition
  (Pi A Ty
    (Pi z1 (Ref Val A) (Pi z2 (Ref Val A) (Pi hz (Ref ValEq A z1 z2)
      (Pi s1 (Ref Val (tArr tNat (tArr A A))) (Pi s2 (Ref Val (tArr tNat (tArr A A)))
        (Pi hs (Ref ValEq (tArr tNat (tArr A A)) s1 s2)
          (Pi n1 Nat (Pi n2 Nat (Pi hn (Id Nat n1 n2)
            (Ref ValEq A (Ref natrec-val A z1 s1 n1) (Ref natrec-val A z2 s2 n2))))))))))))
  (fn A (fn z1 (fn z2 (fn hz (fn s1 (fn s2 (fn hs (fn n1 (fn n2 (fn hn
    (J Nat n1
      (fn m Nat (fn eq (Id Nat n1 m) (Ref ValEq A (Ref natrec-val A z1 s1 n1) (Ref natrec-val A z2 s2 m))))
      (IndG Nat (Params)
        (fn k Nat (Ref ValEq A (Ref natrec-val A z1 s1 k) (Ref natrec-val A z2 s2 k)))
        (Cases
          (Case zero hz)
          (Case succ (fn k (fn ihacc
            (App (App (App (App (App (App hs k) k) (Refl k))
                   (Ref natrec-val A z1 s1 k))
                   (Ref natrec-val A z2 s2 k))
                 ihacc)))))
        (Indices) n1)
      n2 hn)))))))))))))

(: if-val-eq (Definition
  (Pi A Ty
    (Pi c1 Bit (Pi c2 Bit (Pi hc (Id Bit c1 c2)
      (Pi t1 (Ref Val A) (Pi t2 (Ref Val A) (Pi ht (Ref ValEq A t1 t2)
        (Pi e1 (Ref Val A) (Pi e2 (Ref Val A) (Pi he (Ref ValEq A e1 e2)
          (Ref ValEq A (Ref if-val A c1 t1 e1) (Ref if-val A c2 t2 e2))))))))))))
  (fn A (fn c1 (fn c2 (fn hc (fn t1 (fn t2 (fn ht (fn e1 (fn e2 (fn he
    (J Bit c1
      (fn b Bit (fn eq (Id Bit c1 b) (Ref ValEq A (Ref if-val A c1 t1 e1) (Ref if-val A b t2 e2))))
      (IndG Bit (Params)
        (fn b Bit (Ref ValEq A (Ref if-val A b t1 e1) (Ref if-val A b t2 e2)))
        (Cases (Case bf he) (Case bt ht))
        (Indices) c1)
      c2 hc)))))))))))))

(: EnvRenRel (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi r (Ref Ren G D) (Pi envD (Ref Env D) (Pi envG (Ref Env G) (Sort 0))))))
  (fn G (fn D (fn r (fn envD (fn envG
    (Pi X Ty (Pi v (Var G X)
      (Ref ValEq X (Ref lookup D X (App (App r X) v) envD) (Ref lookup G X v envG)))))))))))

(: LiftEnvRenMotive (Definition (Pi G (List Ty) (Pi X Ty (Pi v (Var G X) (Sort 0))))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Pi v (Var xs X) (Sort 0))))
      (Cases
        (Case nil (fn X (fn v Unit)))
        (Case cons (fn A (fn rest (fn ih (fn X (fn v
          (Pi D (List Ty) (Pi r (Ref Ren rest D)
            (Pi envD (Ref Env D) (Pi envG (Ref Env rest)
              (Pi hEnv (Ref EnvRenRel rest D r envD envG)
                (Pi xD (Ref Val A) (Pi xG (Ref Val A)
                  (Pi hx (Ref ValEq A xD xG)
                    (Ref ValEq X
                      (Ref lookup (cons Ty A D) X (Ref liftRen rest D A r X v) (Pair xD envD))
                      (Ref lookup (cons Ty A rest) X v (Pair xG envG))))))))))))))))))
      (Indices) G))))

(: liftEnvRenRel (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi A Ty (Pi r (Ref Ren G D)
    (Pi envD (Ref Env D) (Pi envG (Ref Env G)
      (Pi hEnv (Ref EnvRenRel G D r envD envG)
        (Pi xD (Ref Val A) (Pi xG (Ref Val A)
          (Pi hx (Ref ValEq A xD xG)
            (Ref EnvRenRel (cons Ty A G) (cons Ty A D) (Ref liftRen G D A r) (Pair xD envD) (Pair xG envG))))))))))))
  (fn G (fn D (fn A (fn r (fn envD (fn envG (fn hEnv (fn xD (fn xG (fn hx (fn X (fn v
    (App (App (App (App (App (App (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn x (Var ctx T) (Ref LiftEnvRenMotive ctx T x))))
        (Cases
          (Case vz (fn ctx (fn T (fn D0 (fn r0 (fn eD (fn eG (fn hE (fn aD (fn aG (fn ha ha)))))))))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn D0 (fn r0 (fn eD (fn eG (fn hE (fn aD (fn aG (fn ha
            (App (App hE T) tail))))))))))))))))
        (Indices (cons Ty A G) X) v)
      D) r) envD) envG) hEnv) xD) xG) hx)))))))))))))))

; Semantic renaming soundness: evaluating a renamed term equals evaluating the
; original term in any environment related along the renaming.
(: eval-ren (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A)
    (Pi D (List Ty) (Pi r (Ref Ren G D)
      (Pi envD (Ref Env D) (Pi envG (Ref Env G)
        (Pi hEnv (Ref EnvRenRel G D r envD envG)
          (Ref ValEq A (Ref eval D A (Ref ren G A t D r) envD) (Ref eval G A t envG))))))))))
  (fn G (fn A (fn t
    (IndG Term (Params)
      (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T)
        (Pi D (List Ty) (Pi r (Ref Ren ctx D)
          (Pi envD (Ref Env D) (Pi envG (Ref Env ctx)
            (Pi hEnv (Ref EnvRenRel ctx D r envD envG)
              (Ref ValEq T (Ref eval D T (Ref ren ctx T tm D r) envD) (Ref eval ctx T tm envG))))))))))
      (Cases
        (Case tvar (fn ctx (fn T (fn v (fn D (fn r (fn eD (fn eG (fn hE (App (App hE T) v))))))))))
        (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn D (fn r (fn eD (fn eG (fn hE
          (fn xD (fn xG (fn hx
            (App (App (App (App (App ih (cons Ty A0 D)) (Ref liftRen ctx D A0 r))
              (Pair xD eD)) (Pair xG eG))
              (Ref liftEnvRenRel ctx D A0 r eD eG hE xD xG hx))))))))))))))))
        (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn D (fn r (fn eD (fn eG (fn hE
          (App (App (App
            (App (App (App (App (App ihf D) r) eD) eG) hE)
            (Ref eval D A0 (Ref ren ctx A0 a D r) eD))
            (Ref eval ctx A0 a eG))
            (App (App (App (App (App iha D) r) eD) eG) hE)))))))))))))))
        (Case tzero (fn ctx (fn D (fn r (fn eD (fn eG (fn hE (Refl zero))))))))
        (Case tsucc (fn ctx (fn n (fn ihn (fn D (fn r (fn eD (fn eG (fn hE
          (Ref cong Nat Nat (fn k (succ k))
            (Ref eval D tNat (Ref ren ctx tNat n D r) eD)
            (Ref eval ctx tNat n eG)
            (App (App (App (App (App ihn D) r) eD) eG) hE)))))))))))
        (Case tnatrec (fn ctx (fn T (fn z (fn s (fn n (fn ihz (fn ihs (fn ihn (fn D (fn r (fn eD (fn eG (fn hE
          (Ref natrec-val-eq T
            (Ref eval D T (Ref ren ctx T z D r) eD)
            (Ref eval ctx T z eG)
            (App (App (App (App (App ihz D) r) eD) eG) hE)
            (Ref eval D (tArr tNat (tArr T T)) (Ref ren ctx (tArr tNat (tArr T T)) s D r) eD)
            (Ref eval ctx (tArr tNat (tArr T T)) s eG)
            (App (App (App (App (App ihs D) r) eD) eG) hE)
            (Ref eval D tNat (Ref ren ctx tNat n D r) eD)
            (Ref eval ctx tNat n eG)
            (App (App (App (App (App ihn D) r) eD) eG) hE))))))))))))))))
        (Case tfalse (fn ctx (fn D (fn r (fn eD (fn eG (fn hE (Refl bf))))))))
        (Case ttrue (fn ctx (fn D (fn r (fn eD (fn eG (fn hE (Refl bt))))))))
        (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn D (fn r (fn eD (fn eG (fn hE
          (Ref if-val-eq T
            (Ref eval D tBool (Ref ren ctx tBool c D r) eD)
            (Ref eval ctx tBool c eG)
            (App (App (App (App (App ihc D) r) eD) eG) hE)
            (Ref eval D T (Ref ren ctx T th D r) eD)
            (Ref eval ctx T th eG)
            (App (App (App (App (App iht D) r) eD) eG) hE)
            (Ref eval D T (Ref ren ctx T el D r) eD)
            (Ref eval ctx T el eG)
            (App (App (App (App (App ihe D) r) eD) eG) hE))))))))))))))))
        (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r0 (fn ihl (fn ihr (fn D (fn r (fn eD (fn eG (fn hE
          (Pair (App (App (App (App (App ihl D) r) eD) eG) hE)
                (App (App (App (App (App ihr D) r) eD) eG) hE)))))))))))))))
        (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn r (fn eD (fn eG (fn hE
          (Fst (App (App (App (App (App ihp D) r) eD) eG) hE)))))))))))))
        (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn r (fn eD (fn eG (fn hE
          (Snd (App (App (App (App (App ihp D) r) eD) eG) hE))))))))))))))
      (Indices G A) t))))))

(: EnvSelfRel (Definition (Pi G (List Ty) (Pi env (Ref Env G) (Sort 0)))
  (fn G (fn env (Ref EnvRenRel G G (Ref idRen G) env env)))))

(: LiftSelfMotive (Definition (Pi G (List Ty) (Pi X Ty (Pi v (Var G X) (Sort 0))))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Pi v (Var xs X) (Sort 0))))
      (Cases
        (Case nil (fn X (fn v Unit)))
        (Case cons (fn A (fn rest (fn ih (fn X (fn v
          (Pi env (Ref Env rest) (Pi h (Ref EnvSelfRel rest env)
            (Pi x (Ref Val A) (Pi hx (Ref ValEq A x x)
              (Ref ValEq X
                (Ref lookup (cons Ty A rest) X v (Pair x env))
                (Ref lookup (cons Ty A rest) X v (Pair x env))))))))))))))
      (Indices) G))))

(: liftEnvSelfRel (Definition
  (Pi G (List Ty) (Pi A Ty (Pi env (Ref Env G) (Pi h (Ref EnvSelfRel G env)
    (Pi x (Ref Val A) (Pi hx (Ref ValEq A x x)
      (Ref EnvSelfRel (cons Ty A G) (Pair x env))))))))
  (fn G (fn A (fn env (fn h (fn x (fn hx (fn X (fn v
    (App (App (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref LiftSelfMotive ctx T u))))
        (Cases
          (Case vz (fn ctx (fn T (fn e (fn he (fn a (fn ha ha)))))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn e (fn he (fn a (fn ha
            (App (App he T) tail))))))))))))
        (Indices (cons Ty A G) X) v)
      env) h) x) hx)))))))))))

(: EnvSubRel (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi s (Ref Sub G D) (Pi envD (Ref Env D) (Pi envG (Ref Env G) (Sort 0))))))
  (fn G (fn D (fn s (fn envD (fn envG
    (Pi X Ty (Pi v (Var G X)
      (Ref ValEq X (Ref eval D X (App (App s X) v) envD) (Ref lookup G X v envG)))))))))))

(: LiftEnvSubMotive (Definition (Pi G (List Ty) (Pi X Ty (Pi v (Var G X) (Sort 0))))
  (fn G
    (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Pi v (Var xs X) (Sort 0))))
      (Cases
        (Case nil (fn X (fn v Unit)))
        (Case cons (fn A (fn rest (fn ih (fn X (fn v
          (Pi D (List Ty) (Pi s (Ref Sub rest D)
            (Pi envD (Ref Env D) (Pi envG (Ref Env rest)
              (Pi hD (Ref EnvSelfRel D envD)
                (Pi hS (Ref EnvSubRel rest D s envD envG)
                  (Pi xD (Ref Val A) (Pi xG (Ref Val A)
                    (Pi hx (Ref ValEq A xD xG)
                      (Ref ValEq X
                        (Ref eval (cons Ty A D) X (Ref liftSub rest D A s X v) (Pair xD envD))
                        (Ref lookup (cons Ty A rest) X v (Pair xG envG)))))))))))))))))))
      (Indices) G))))

(: liftEnvSubRel (Definition
  (Pi G (List Ty) (Pi D (List Ty) (Pi A Ty (Pi s (Ref Sub G D)
    (Pi envD (Ref Env D) (Pi envG (Ref Env G)
      (Pi hD (Ref EnvSelfRel D envD)
        (Pi hS (Ref EnvSubRel G D s envD envG)
          (Pi xD (Ref Val A) (Pi xG (Ref Val A)
            (Pi hx (Ref ValEq A xD xG)
              (Ref EnvSubRel (cons Ty A G) (cons Ty A D) (Ref liftSub G D A s) (Pair xD envD) (Pair xG envG)))))))))))))
  (fn G (fn D (fn A (fn s (fn envD (fn envG (fn hD (fn hS (fn xD (fn xG (fn hx (fn X (fn v
    (App (App (App (App (App (App (App (App (App
      (IndG Var (Params)
        (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref LiftEnvSubMotive ctx T u))))
        (Cases
          (Case vz (fn ctx (fn T (fn D0 (fn s0 (fn eD (fn eG (fn heD (fn heS (fn aD (fn aG (fn ha ha))))))))))))
          (Case vs (fn ctx (fn T (fn B (fn tail (fn ih (fn D0 (fn s0 (fn eD (fn eG (fn heD (fn heS (fn aD (fn aG (fn ha
            (Ref valEq-trans T
              (Ref eval (cons Ty B D0) T (Ref ren D0 T (App (App s0 T) tail) (cons Ty B D0) (Ref wkRen D0 B)) (Pair aD eD))
              (Ref eval D0 T (App (App s0 T) tail) eD)
              (Ref lookup ctx T tail eG)
              (Ref eval-ren D0 T (App (App s0 T) tail) (cons Ty B D0) (Ref wkRen D0 B) (Pair aD eD) eD heD)
              (App (App heS T) tail))))))))))))))))))
        (Indices (cons Ty A G) X) v)
      D) s) envD) envG) hD) hS) xD) xG) hx))))))))))))))))

; Semantic substitution soundness under any self-related target environment.
(: eval-sub (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A)
    (Pi D (List Ty) (Pi s (Ref Sub G D)
      (Pi envD (Ref Env D) (Pi envG (Ref Env G)
        (Pi hD (Ref EnvSelfRel D envD)
          (Pi hS (Ref EnvSubRel G D s envD envG)
            (Ref ValEq A (Ref eval D A (Ref sub G A t D s) envD) (Ref eval G A t envG)))))))))))
  (fn G (fn A (fn t
    (IndG Term (Params)
      (fn ctx (List Ty) (fn T Ty (fn tm (Term ctx T)
        (Pi D (List Ty) (Pi s (Ref Sub ctx D)
          (Pi envD (Ref Env D) (Pi envG (Ref Env ctx)
            (Pi hD (Ref EnvSelfRel D envD)
              (Pi hS (Ref EnvSubRel ctx D s envD envG)
                (Ref ValEq T (Ref eval D T (Ref sub ctx T tm D s) envD) (Ref eval ctx T tm envG)))))))))))
      (Cases
        (Case tvar (fn ctx (fn T (fn v (fn D (fn s (fn eD (fn eG (fn hD (fn hS (App (App hS T) v)))))))))))
        (Case tlam (fn ctx (fn A0 (fn B0 (fn body (fn ih (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (fn xD (fn xG (fn hx
            (App (App (App (App (App (App ih (cons Ty A0 D)) (Ref liftSub ctx D A0 s))
              (Pair xD eD)) (Pair xG eG))
              (Ref liftEnvSelfRel D A0 eD hD xD (Ref valEq-trans A0 xD xG xD hx (Ref valEq-sym A0 xD xG hx))))
              (Ref liftEnvSubRel ctx D A0 s eD eG hD hS xD xG hx)))))))))))))))))
        (Case tapp (fn ctx (fn A0 (fn B0 (fn f (fn a (fn ihf (fn iha (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (App (App (App
            (App (App (App (App (App (App ihf D) s) eD) eG) hD) hS)
            (Ref eval D A0 (Ref sub ctx A0 a D s) eD))
            (Ref eval ctx A0 a eG))
            (App (App (App (App (App (App iha D) s) eD) eG) hD) hS))))))))))))))))
        (Case tzero (fn ctx (fn D (fn s (fn eD (fn eG (fn hD (fn hS (Refl zero)))))))))
        (Case tsucc (fn ctx (fn n (fn ihn (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Ref cong Nat Nat (fn k (succ k))
            (Ref eval D tNat (Ref sub ctx tNat n D s) eD)
            (Ref eval ctx tNat n eG)
            (App (App (App (App (App (App ihn D) s) eD) eG) hD) hS))))))))))))
        (Case tnatrec (fn ctx (fn T (fn z (fn st (fn n (fn ihz (fn ihs (fn ihn (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Ref natrec-val-eq T
            (Ref eval D T (Ref sub ctx T z D s) eD)
            (Ref eval ctx T z eG)
            (App (App (App (App (App (App ihz D) s) eD) eG) hD) hS)
            (Ref eval D (tArr tNat (tArr T T)) (Ref sub ctx (tArr tNat (tArr T T)) st D s) eD)
            (Ref eval ctx (tArr tNat (tArr T T)) st eG)
            (App (App (App (App (App (App ihs D) s) eD) eG) hD) hS)
            (Ref eval D tNat (Ref sub ctx tNat n D s) eD)
            (Ref eval ctx tNat n eG)
            (App (App (App (App (App (App ihn D) s) eD) eG) hD) hS)))))))))))))))))
        (Case tfalse (fn ctx (fn D (fn s (fn eD (fn eG (fn hD (fn hS (Refl bf)))))))))
        (Case ttrue (fn ctx (fn D (fn s (fn eD (fn eG (fn hD (fn hS (Refl bt)))))))))
        (Case tif (fn ctx (fn T (fn c (fn th (fn el (fn ihc (fn iht (fn ihe (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Ref if-val-eq T
            (Ref eval D tBool (Ref sub ctx tBool c D s) eD)
            (Ref eval ctx tBool c eG)
            (App (App (App (App (App (App ihc D) s) eD) eG) hD) hS)
            (Ref eval D T (Ref sub ctx T th D s) eD)
            (Ref eval ctx T th eG)
            (App (App (App (App (App (App iht D) s) eD) eG) hD) hS)
            (Ref eval D T (Ref sub ctx T el D s) eD)
            (Ref eval ctx T el eG)
            (App (App (App (App (App (App ihe D) s) eD) eG) hD) hS)))))))))))))))))
        (Case tpair (fn ctx (fn A0 (fn B0 (fn l (fn r0 (fn ihl (fn ihr (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Pair (App (App (App (App (App (App ihl D) s) eD) eG) hD) hS)
                (App (App (App (App (App (App ihr D) s) eD) eG) hD) hS))))))))))))))))
        (Case tfst (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Fst (App (App (App (App (App (App ihp D) s) eD) eG) hD) hS))))))))))))))
        (Case tsnd (fn ctx (fn A0 (fn B0 (fn p (fn ihp (fn D (fn s (fn eD (fn eG (fn hD (fn hS
          (Snd (App (App (App (App (App (App ihp D) s) eD) eG) hD) hS)))))))))))))))
      (Indices G A) t))))))

; Empty contexts contain no variables, giving vacuous self-relation on ().
(: NonEmptyCtx (Definition (Pi G (List Ty) (Sort 0))
  (fn G (IndG List (Params Ty) (fn xs (List Ty) (Sort 0))
    (Cases (Case nil Void) (Case cons (fn A (fn rest (fn ih Unit)))))
    (Indices) G))))

(: var-nonempty (Definition (Pi G (List Ty) (Pi A Ty (Pi v (Var G A) (Ref NonEmptyCtx G))))
  (fn G (fn A (fn v (IndG Var (Params)
    (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref NonEmptyCtx ctx))))
    (Cases (Case vz (fn ctx (fn T ()))) (Case vs (fn ctx (fn T (fn B (fn tail (fn ih ())))))))
    (Indices G A) v))))))

(: emptyEnvSelfRel (Definition (Ref EnvSelfRel (nil Ty) ())
  (fn X (fn v (IndG Void (Params)
    (fn e Void (Ref ValEq X (Ref lookup (nil Ty) X v ()) (Ref lookup (nil Ty) X v ())))
    (Cases) (Indices) (Ref var-nonempty (nil Ty) X v))))))

(: eval-self (Definition
  (Pi G (List Ty) (Pi A Ty (Pi t (Term G A) (Pi env (Ref Env G)
    (Pi hE (Ref EnvSelfRel G env) (Ref ValEq A (Ref eval G A t env) (Ref eval G A t env)))))))
  (fn G (fn A (fn t (fn env (fn hE
    (Ref valEq-trans A
      (Ref eval G A t env)
      (Ref eval G A (Ref ren G A t G (Ref idRen G)) env)
      (Ref eval G A t env)
      (Ref valEq-sym A
        (Ref eval G A (Ref ren G A t G (Ref idRen G)) env)
        (Ref eval G A t env)
        (Ref eval-ren G A t G (Ref idRen G) env env hE))
      (Ref eval-ren G A t G (Ref idRen G) env env hE)))))))))

(: SingleSubRelMotive (Definition (Pi G (List Ty) (Pi X Ty (Pi v (Var G X) (Sort 0))))
  (fn G (IndG List (Params Ty) (fn xs (List Ty) (Pi X Ty (Pi v (Var xs X) (Sort 0))))
    (Cases
      (Case nil (fn X (fn v Unit)))
      (Case cons (fn A (fn rest (fn ih (fn X (fn v
        (Pi arg (Term rest A) (Pi env (Ref Env rest)
          (Pi hE (Ref EnvSelfRel rest env)
            (Pi hA (Ref ValEq A (Ref eval rest A arg env) (Ref eval rest A arg env))
              (Ref ValEq X
                (Ref eval rest X (Ref singleSub rest A arg X v) env)
                (Ref lookup (cons Ty A rest) X v (Pair (Ref eval rest A arg env) env))))))))))))))
    (Indices) G))))

; Full syntactic beta-reduction soundness: substituting arg into body preserves
; denotation in every self-related environment (including under binders).
(: eval-beta (Definition
  (Pi G (List Ty) (Pi A Ty (Pi B Ty
    (Pi body (Term (cons Ty A G) B) (Pi arg (Term G A)
      (Pi env (Ref Env G) (Pi hE (Ref EnvSelfRel G env)
        (Ref ValEq B
          (Ref eval G B (Ref sub1 G A B body arg) env)
          (Ref eval G B (tapp G A B (tlam G A B body) arg) env)))))))))
  (fn G (fn A (fn B (fn body (fn arg (fn env (fn hE
    (Ref eval-sub (cons Ty A G) B body G (Ref singleSub G A arg) env (Pair (Ref eval G A arg env) env) hE
      (fn X (fn v
        (App (App (App (App
          (IndG Var (Params)
            (fn ctx (List Ty) (fn T Ty (fn u (Var ctx T) (Ref SingleSubRelMotive ctx T u))))
            (Cases
              (Case vz (fn ctx (fn T (fn a0 (fn e0 (fn he0 (fn ha0 ha0)))))))
              (Case vs (fn ctx (fn T (fn B0 (fn tail (fn ih (fn a0 (fn e0 (fn he0 (fn ha0
                (App (App he0 T) tail))))))))))))
            (Indices (cons Ty A G) X) v)
          arg) env) hE)
          (Ref eval-self G A arg env hE))))))))))))))

; ============================================================================
; 5. Object-Language Library and Higher-Order Programs
; ============================================================================

(: tN2N (Definition Ty (tArr tNat tNat)))
(: tN2N2N (Definition Ty (tArr tNat (Ref tN2N))))
(: tPairNN (Definition Ty (tProd tNat tNat)))

(: tm-num (Definition (Pi G (List Ty) (Pi n Nat (Term G tNat)))
  (fn G (fn n
    (IndG Nat (Params) (fn k Nat (Term G tNat))
      (Cases (Case zero (tzero G)) (Case succ (fn k (fn ih (tsucc G ih)))))
      (Indices) n)))))

(: eval-tm-num (Definition
  (Pi G (List Ty) (Pi n Nat (Pi env (Ref Env G) (Id Nat (Ref eval G tNat (Ref tm-num G n) env) n))))
  (fn G (fn n (fn env
    (IndG Nat (Params) (fn k Nat (Id Nat (Ref eval G tNat (Ref tm-num G k) env) k))
      (Cases
        (Case zero (Refl zero))
        (Case succ (fn k (fn ih
          (Ref cong Nat Nat (fn j (succ j)) (Ref eval G tNat (Ref tm-num G k) env) k ih)))))
      (Indices) n))))))

(: tm-v0 (Definition (Pi G (List Ty) (Pi A Ty (Term (cons Ty A G) A)))
  (fn G (fn A (tvar (cons Ty A G) A (vz G A))))))

(: tm-v1 (Definition (Pi G (List Ty) (Pi A Ty (Pi B Ty (Term (cons Ty B (cons Ty A G)) A))))
  (fn G (fn A (fn B (tvar (cons Ty B (cons Ty A G)) A (vs (cons Ty A G) A B (vz G A))))))))

(: tm-v2 (Definition (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi C Ty
    (Term (cons Ty C (cons Ty B (cons Ty A G))) A)))))
  (fn G (fn A (fn B (fn C
    (tvar (cons Ty C (cons Ty B (cons Ty A G))) A
      (vs (cons Ty B (cons Ty A G)) A C (vs (cons Ty A G) A B (vz G A))))))))))

; add = \m. \n. natrec n (\k. \acc. succ acc) m
(: tm-add (Definition (Pi G (List Ty) (Term G (Ref tN2N2N)))
  (fn G
    (tlam G tNat (Ref tN2N)
      (tlam (cons Ty tNat G) tNat tNat
        (tnatrec (cons Ty tNat (cons Ty tNat G)) tNat
          (Ref tm-v0 (cons Ty tNat G) tNat)
          (tlam (cons Ty tNat (cons Ty tNat G)) tNat (Ref tN2N)
            (tlam (cons Ty tNat (cons Ty tNat (cons Ty tNat G))) tNat tNat
              (tsucc (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty tNat G))))
                (Ref tm-v0 (cons Ty tNat (cons Ty tNat (cons Ty tNat G))) tNat))))
          (Ref tm-v1 G tNat tNat)))))))

; mul = \m. \n. natrec 0 (\k. \acc. add n acc) m
(: tm-mul (Definition (Pi G (List Ty) (Term G (Ref tN2N2N)))
  (fn G
    (tlam G tNat (Ref tN2N)
      (tlam (cons Ty tNat G) tNat tNat
        (tnatrec (cons Ty tNat (cons Ty tNat G)) tNat
          (tzero (cons Ty tNat (cons Ty tNat G)))
          (tlam (cons Ty tNat (cons Ty tNat G)) tNat (Ref tN2N)
            (tlam (cons Ty tNat (cons Ty tNat (cons Ty tNat G))) tNat tNat
              (tapp (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty tNat G)))) tNat tNat
                (tapp (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty tNat G)))) tNat (Ref tN2N)
                  (Ref tm-add (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty tNat G)))))
                  (Ref tm-v2 (cons Ty tNat G) tNat tNat tNat))
                (Ref tm-v0 (cons Ty tNat (cons Ty tNat (cons Ty tNat G))) tNat))))
          (Ref tm-v1 G tNat tNat)))))))

; iszero = \n. natrec true (\k. \acc. false) n
(: tm-iszero (Definition (Pi G (List Ty) (Term G (tArr tNat tBool)))
  (fn G
    (tlam G tNat tBool
      (tnatrec (cons Ty tNat G) tBool
        (ttrue (cons Ty tNat G))
        (tlam (cons Ty tNat G) tNat (tArr tBool tBool)
          (tlam (cons Ty tNat (cons Ty tNat G)) tBool tBool
            (tfalse (cons Ty tBool (cons Ty tNat (cons Ty tNat G))))))
        (Ref tm-v0 G tNat))))))

; compose : (A -> B) -> (C -> A) -> C -> B
(: tm-compose (Definition
  (Pi G (List Ty) (Pi A Ty (Pi B Ty (Pi C Ty
    (Term G (tArr (tArr A B) (tArr (tArr C A) (tArr C B))))))))
  (fn G (fn A (fn B (fn C
    (tlam G (tArr A B) (tArr (tArr C A) (tArr C B))
      (tlam (cons Ty (tArr A B) G) (tArr C A) (tArr C B)
        (tlam (cons Ty (tArr C A) (cons Ty (tArr A B) G)) C B
          (tapp (cons Ty C (cons Ty (tArr C A) (cons Ty (tArr A B) G))) A B
            (Ref tm-v2 G (tArr A B) (tArr C A) C)
            (tapp (cons Ty C (cons Ty (tArr C A) (cons Ty (tArr A B) G))) C A
              (Ref tm-v1 (cons Ty (tArr A B) G) (tArr C A) C)
              (Ref tm-v0 (cons Ty (tArr C A) (cons Ty (tArr A B) G)) C))))))))))))

; twice : (A -> A) -> (A -> A), usable at order 2 and order 3
(: tm-twice (Definition
  (Pi G (List Ty) (Pi A Ty (Term G (tArr (tArr A A) (tArr A A)))))
  (fn G (fn A
    (tlam G (tArr A A) (tArr A A)
      (tlam (cons Ty (tArr A A) G) A A
        (tapp (cons Ty A (cons Ty (tArr A A) G)) A A
          (Ref tm-v1 G (tArr A A) A)
          (tapp (cons Ty A (cons Ty (tArr A A) G)) A A
            (Ref tm-v1 G (tArr A A) A)
            (Ref tm-v0 (cons Ty (tArr A A) G) A)))))))))

; fib via product-state natrec: (0, 1) stepped by (a, b) -> (b, a + b)
(: tm-fib (Definition (Pi G (List Ty) (Term G (Ref tN2N)))
  (fn G
    (tlam G tNat tNat
      (tfst (cons Ty tNat G) tNat tNat
        (tnatrec (cons Ty tNat G) (Ref tPairNN)
          (tpair (cons Ty tNat G) tNat tNat
            (tzero (cons Ty tNat G))
            (tsucc (cons Ty tNat G) (tzero (cons Ty tNat G))))
          (tlam (cons Ty tNat G) tNat (tArr (Ref tPairNN) (Ref tPairNN))
            (tlam (cons Ty tNat (cons Ty tNat G)) (Ref tPairNN) (Ref tPairNN)
              (tpair (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat tNat
                (tsnd (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat tNat
                  (Ref tm-v0 (cons Ty tNat (cons Ty tNat G)) (Ref tPairNN)))
                (tapp (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat tNat
                  (tapp (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat (Ref tN2N)
                    (Ref tm-add (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))))
                    (tfst (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat tNat
                      (Ref tm-v0 (cons Ty tNat (cons Ty tNat G)) (Ref tPairNN))))
                  (tsnd (cons Ty (Ref tPairNN) (cons Ty tNat (cons Ty tNat G))) tNat tNat
                    (Ref tm-v0 (cons Ty tNat (cons Ty tNat G)) (Ref tPairNN)))))))
          (Ref tm-v0 G tNat)))))))

; Ackermann's function via higher-order natrec at function type (Nat -> Nat).
(: tm-ack (Definition (Pi G (List Ty) (Term G (Ref tN2N2N)))
  (fn G
    (tlam G tNat (Ref tN2N)
      (tnatrec (cons Ty tNat G) (Ref tN2N)
        (tlam (cons Ty tNat G) tNat tNat
          (tsucc (cons Ty tNat (cons Ty tNat G)) (Ref tm-v0 (cons Ty tNat G) tNat)))
        (tlam (cons Ty tNat G) tNat (tArr (Ref tN2N) (Ref tN2N))
          (tlam (cons Ty tNat (cons Ty tNat G)) (Ref tN2N) (Ref tN2N)
            (tlam (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))) tNat tNat
              (tnatrec (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))) tNat
                (tapp (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))) tNat tNat
                  (Ref tm-v1 (cons Ty tNat (cons Ty tNat G)) (Ref tN2N) tNat)
                  (tsucc (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))))
                    (tzero (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))))))
                (tlam (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))) tNat (Ref tN2N)
                  (tlam (cons Ty tNat (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))))) tNat tNat
                    (tapp (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))))) tNat tNat
                      (tvar (cons Ty tNat (cons Ty tNat (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))))) (Ref tN2N)
                        (vs (cons Ty tNat (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))))) (Ref tN2N) tNat
                          (vs (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G)))) (Ref tN2N) tNat
                            (vs (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))) (Ref tN2N) tNat
                              (vz (cons Ty tNat (cons Ty tNat G)) (Ref tN2N))))))
                      (Ref tm-v0 (cons Ty tNat (cons Ty tNat (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))))) tNat))))
                (Ref tm-v0 (cons Ty (Ref tN2N) (cons Ty tNat (cons Ty tNat G))) tNat)))))
        (Ref tm-v0 G tNat))))))

; Higher-order conditional returning a function: \b. if b then (\x. x + x) else (\x. x + 1)
(: tm-branch-fn (Definition (Pi G (List Ty) (Term G (tArr tBool (Ref tN2N))))
  (fn G
    (tlam G tBool (Ref tN2N)
      (tif (cons Ty tBool G) (Ref tN2N)
        (Ref tm-v0 G tBool)
        (tlam (cons Ty tBool G) tNat tNat
          (tapp (cons Ty tNat (cons Ty tBool G)) tNat tNat
            (tapp (cons Ty tNat (cons Ty tBool G)) tNat (Ref tN2N)
              (Ref tm-add (cons Ty tNat (cons Ty tBool G)))
              (Ref tm-v0 (cons Ty tBool G) tNat))
            (Ref tm-v0 (cons Ty tBool G) tNat)))
        (tlam (cons Ty tBool G) tNat tNat
          (tsucc (cons Ty tNat (cons Ty tBool G)) (Ref tm-v0 (cons Ty tBool G) tNat))))))))

; Capture-avoiding beta redex in open context [tNat]:
; ((\x. \y. x + y) (y_outer + 1)) applied to 4 under y_outer = 2 gives 7.
(: tm-capture-body (Definition (Term (cons Ty tNat (cons Ty tNat (nil Ty))) (Ref tN2N))
  (tlam (cons Ty tNat (cons Ty tNat (nil Ty))) tNat tNat
    (tapp (cons Ty tNat (cons Ty tNat (cons Ty tNat (nil Ty)))) tNat tNat
      (tapp (cons Ty tNat (cons Ty tNat (cons Ty tNat (nil Ty)))) tNat (Ref tN2N)
        (Ref tm-add (cons Ty tNat (cons Ty tNat (cons Ty tNat (nil Ty)))))
        (Ref tm-v1 (cons Ty tNat (nil Ty)) tNat tNat))
      (Ref tm-v0 (cons Ty tNat (cons Ty tNat (nil Ty))) tNat)))))

(: tm-capture-arg (Definition (Term (cons Ty tNat (nil Ty)) tNat)
  (tsucc (cons Ty tNat (nil Ty)) (Ref tm-v0 (nil Ty) tNat))))

; Revise-and-replay subjects: tm-shifted depends on tm-offset; tm-fib-5 does not.
(: tm-offset (Definition (Term (nil Ty) tNat)
  (tsucc (nil Ty) (tzero (nil Ty)))))

(: tm-shifted (Definition (Term (nil Ty) tNat)
  (tapp (nil Ty) tNat tNat
    (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty))
      (Ref tm-num (nil Ty) (succ (succ (succ zero)))))
    (Ref tm-offset))))

(: tm-fib-5 (Definition (Term (nil Ty) tNat)
  (tapp (nil Ty) tNat tNat
    (Ref tm-fib (nil Ty))
    (Ref tm-num (nil Ty) (succ (succ (succ (succ (succ zero)))))))))

; Readout helpers for closed Nat and Bit results.
(= (eval-nat-checked $term)
   (case (type:normal (Ref eval (nil Ty) tNat $term ()))
     (((Normal Nat $v) (nat:read $v))
      ($other $other))))

(= (eval-bit-checked $term)
   (case (type:normal (Ref eval (nil Ty) tBool $term ()))
     (((Normal Bit $v) $v)
      ($other $other))))

(= (verdict-tag $res)
   (case $res
     (((Rejected $why $claim) (Rejected $why))
      ((Residual $why $claim) (Residual $why))
      ((Judged $sig $q (Equal $T)) Equal)
      ((Judged $sig $q (Rejected $why $claim)) (Rejected $why))
      ((Judged $sig $q (Normal Nat $v)) (NormalNat (nat:read $v)))
      ($other $other))))

(= (replace-record $doc $target $replacement)
   (cons-atom Source
     (map-atom (cdr-atom $doc) $row
       (case $row
         (((Record (: $name $spec))
           (if (== $name $target) $replacement $row))
          ($keep $keep))))))

; === DEMO ===

; 1. Evaluated higher-order System T programs (checked normalizer + direct Ref).
!(let* (($n0 (quote (Ref tm-num (nil Ty) zero)))
        ($n1 (quote (Ref tm-num (nil Ty) (succ zero))))
        ($n2 (quote (Ref tm-num (nil Ty) (succ (succ zero)))))
        ($n3 (quote (Ref tm-num (nil Ty) (succ (succ (succ zero))))))
        ($n4 (quote (Ref tm-num (nil Ty) (succ (succ (succ (succ zero)))))))
        ($inc (quote (tlam (nil Ty) tNat tNat (tsucc (cons Ty tNat (nil Ty)) (Ref tm-v0 (nil Ty) tNat)))))
        ($add2 (quote (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) $n2)))
        ($mul3 (quote (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-mul (nil Ty)) $n3)))
        ($add-3-4 (quote (tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) $n3) $n4)))
        ($mul-3-4 (quote (tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-mul (nil Ty)) $n3) $n4)))
        ($comp (quote (tapp (nil Ty) tNat tNat
                        (tapp (nil Ty) (Ref tN2N) (Ref tN2N)
                          (tapp (nil Ty) (Ref tN2N) (tArr (Ref tN2N) (Ref tN2N))
                            (Ref tm-compose (nil Ty) tNat tNat tNat) $add2)
                          $mul3)
                        $n4)))
        ($twice2 (quote (tapp (nil Ty) tNat tNat
                          (tapp (nil Ty) (Ref tN2N) (Ref tN2N)
                            (tapp (nil Ty) (tArr (Ref tN2N) (Ref tN2N)) (tArr (Ref tN2N) (Ref tN2N))
                              (Ref tm-twice (nil Ty) (Ref tN2N))
                              (Ref tm-twice (nil Ty) tNat))
                            $inc)
                          $n1)))
        ($ack-3-1 (quote (tapp (nil Ty) tNat tNat (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-ack (nil Ty)) $n3) $n1)))
        ($br-t (quote (tapp (nil Ty) tNat tNat (tapp (nil Ty) tBool (Ref tN2N) (Ref tm-branch-fn (nil Ty)) (ttrue (nil Ty))) $n3)))
        ($br-f (quote (tapp (nil Ty) tNat tNat (tapp (nil Ty) tBool (Ref tN2N) (Ref tm-branch-fn (nil Ty)) (tfalse (nil Ty))) $n3)))
        ($iz0 (quote (tapp (nil Ty) tNat tBool (Ref tm-iszero (nil Ty)) $n0)))
        ($iz2 (quote (tapp (nil Ty) tNat tBool (Ref tm-iszero (nil Ty)) $n2)))
        ($direct-fib (nat:read (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()))))
   (Programs
     (Add (eval-nat-checked $add-3-4))
     (Mul (eval-nat-checked $mul-3-4))
     (IsZero (eval-bit-checked $iz0) (eval-bit-checked $iz2))
     (Compose (eval-nat-checked $comp))
     (TwiceOrder3 (eval-nat-checked $twice2))
     (Fib5 (eval-nat-checked (quote (Ref tm-fib-5))) $direct-fib)
     (Ack31 (eval-nat-checked $ack-3-1))
     (BranchFn (eval-nat-checked $br-t) (eval-nat-checked $br-f))))

; 2. Metatheorems (numeral witness, capture-avoiding beta witness) and partial evaluation.
!(let* (($two (quote (succ (succ zero))))
        ($three (quote (succ (succ (succ zero)))))
        ($four (quote (succ (succ (succ (succ zero))))))
        ($num-pf (type:normal (Ref eval-tm-num (nil Ty) $three ())))
        ($num-ok (case $num-pf
                   (((Normal (Id Nat $lhs $rhs) (Refl $v))
                     (NumWitness (nat:read $lhs) (nat:read $rhs) (nat:read $v)))
                    ($other $other))))
        ($beta-pf (type:normal
          (App (App (App
            (Ref eval-beta (cons Ty tNat (nil Ty)) tNat (Ref tN2N)
              (Ref tm-capture-body) (Ref tm-capture-arg)
              (Pair $two ())
              (Ref liftEnvSelfRel (nil Ty) tNat () (Ref emptyEnvSelfRel) $two (Refl $two)))
            $four) $four) (Refl $four))))
        ($beta-ok (case $beta-pf
                    (((Normal (Id Nat $lhs $rhs) (Refl $v))
                      (BetaWitness (nat:read $lhs) (nat:read $rhs) (nat:read $v)))
                     ($other $other))))
        ($pe (type:normal
          (fn env (Ref Env (cons Ty tNat (nil Ty)))
            (Ref eval (cons Ty tNat (nil Ty)) tNat
              (tapp (cons Ty tNat (nil Ty)) tNat tNat
                (tlam (cons Ty tNat (nil Ty)) tNat tNat
                  (tsucc (cons Ty tNat (cons Ty tNat (nil Ty)))
                    (Ref tm-v0 (cons Ty tNat (nil Ty)) tNat)))
                (tsucc (cons Ty tNat (nil Ty)) (Ref tm-v0 (nil Ty) tNat)))
              env)))))
   (Metatheory $num-ok $beta-ok $pe))

; 3. Open and ill-typed neighbours.
!(bind! &v1 (math:freeze))
!(let* (($open-check (case (type:check $hole (Term (nil Ty) tNat))
                       (((Residual (Equations (Has $v (Term (lists::nil Ty) tNat))) $q) OpenObligation)
                        ($other $other))))
        ($open-review (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat $hole ())))))
        ($bad-scope (verdict-tag (type:check (vz (nil Ty) tNat) (Var (nil Ty) tNat))))
        ($bad-var-ty (verdict-tag (type:check (vz (nil Ty) tBool) (Var (cons Ty tBool (nil Ty)) tNat))))
        ($bad-not-fn (verdict-tag (type:infer (tapp (nil Ty) tNat tNat (tzero (nil Ty)) (tzero (nil Ty))))))
        ($bad-arg-ty (verdict-tag (type:infer (tapp (nil Ty) tNat (Ref tN2N) (Ref tm-add (nil Ty)) (ttrue (nil Ty))))))
        ($bad-branch (verdict-tag (type:infer (tif (nil Ty) tNat (ttrue (nil Ty)) (tzero (nil Ty)) (ttrue (nil Ty))))))
        ($bad-env (verdict-tag (type:infer (Ref eval (cons Ty tNat (nil Ty)) tNat (Ref tm-v0 (nil Ty) tNat) (Pair bt ())))))
        ($bad-proof (verdict-tag (type:check (Refl (succ zero)) (Id Nat (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()) (succ zero))))))
   (Neighbours
     (Open $open-check $open-review)
     (IllTyped $bad-scope $bad-var-ty $bad-not-fn $bad-arg-ty $bad-branch $bad-env $bad-proof)))

; 4. Revise-and-replay controls across harmless, semantic, and broken revisions.
!(let* (($doc (math:document ()))
        ($r-fib (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-fib-5) ())))))
        ($r-shift (math:review &v1 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-shifted) ())))))
        ($recheck-v1 (math:recheck &v1 $r-fib))
        ((Judged $k1 $q1 $ans1) $r-fib)
        ($forged (Judged $k1 $q1 (Normal Nat zero)))
        ($recheck-forged (math:recheck &v1 $forged))
        ; v2: harmless extension adding a new derived term
        ($v2 (module:install (math:document
               (quote ((Record (: tm-extra (Definition (Term (nil Ty) tNat) (tzero (nil Ty))))))))))
        ($recheck-v2 (math:recheck $v2 $r-fib))
        (($c2-fib $c2-shift) (math:carry-all &v1 $v2 ($r-fib $r-shift)))
        ($carry-forged (math:carry &v1 $v2 $forged))
        ($carry-open (math:carry &v1 $v2 (quote (Judged "sig" (type:normal $hole) (Normal Nat zero)))))
        ; v3: semantic revision changing tm-offset from 1 to 2 in place
        ($v3 (module:install (replace-record $doc tm-offset
               (quote (Record (: tm-offset (Definition (Term (nil Ty) tNat)
                 (tsucc (nil Ty) (tsucc (nil Ty) (tzero (nil Ty)))))))))))
        (($c3-fib $c3-shift) (math:carry-all &v1 $v3 ($r-fib $r-shift)))
        ($fresh-v3 (verdict-tag (math:review $v3 (quote (type:normal (Ref eval (nil Ty) tNat (Ref tm-shifted) ()))))))
        ; v4: broken semantic revision swapping if-val branches, caught by if-val-eq
        ($v4 (module:install (replace-record $doc if-val
               (quote (Record (: if-val (Definition
                 (Pi A Ty (Pi c Bit (Pi th (Ref Val A) (Pi el (Ref Val A) (Ref Val A)))))
                 (fn A (fn c (fn th (fn el
                   (IndG Bit (Params) (fn b Bit (Ref Val A))
                     (Cases (Case bf th) (Case bt el))
                     (Indices) c))))))))))))
        ($broken-v4 $v4)
        ($uses-fib (type:uses (Refl (succ (succ (succ (succ (succ zero))))))
                     (Id Nat (Ref eval (nil Ty) tNat (Ref tm-fib-5) ()) (succ (succ (succ (succ (succ zero))))))))
        ($uses-shift (type:uses (Refl (succ (succ (succ (succ zero)))))
                       (Id Nat (Ref eval (nil Ty) tNat (Ref tm-shifted) ()) (succ (succ (succ (succ zero))))))))
   (Revision
     (V1 $recheck-v1 $recheck-forged)
     (V2 $recheck-v2 (verdict-tag $c2-fib) (verdict-tag $c2-shift) $carry-forged $carry-open)
     (V3 (verdict-tag $c3-fib) (verdict-tag $c3-shift) $fresh-v3)
     (V4 $broken-v4)
     (Uses $uses-fib $uses-shift)))
