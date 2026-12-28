; Reading state cells under compound type demands with variables, type
; aliases, polymorphic cells, and computed references with Atom/%Undefined%
; StateMonad parameters.

(: Pair (-> Type Type Type))
(: mkp (-> $a $b (Pair $a $b)))
(: Box (-> Type Type))
(: mkb (-> $a (Box $a)))
(: check-pair (-> (Pair $a $b) $a Bool))
(= (check-pair $p $x) True)
(= (P $x) (Pair $x String))

!(bind! &sp (new-state (mkp 1 "hi")))
(: ref-a (-> Atom))
(= (ref-a) &sp)
(= (mk-wrong) "WRONG")

; Compound type-variable binding prevents sibling-argument soundness bypass.
!(collapse (check-pair (get-state (ref-a)) (mk-wrong)))
!(collapse (check-pair (get-state (ref-a)) 7))

; Marked state values bind variables in compound, alias, nested, and arrow demands.
!(collapse (let $r (metta (get-state &sp) (Pair $a $b) &self) ($r $a $b)))
!(collapse (let $r (metta (get-state &sp) (P $a) &self) ($r $a)))
!(collapse (let $r (metta (get-state (ref-a)) (P $a) &self) ($r $a)))
!(bind! &sb (new-state (mkb 7)))
!(collapse (let $r (metta (get-state &sb) (Box $t) &self) ($r $t)))
!(bind! &sp2 (new-state (mkp 1 2)))
!(collapse (let $r (metta (get-state &sp2) (Pair $a $a) &self) ($r $a)))
!(collapse (let $r (metta (get-state &sp) (Pair $a $a) &self) ($r $a)))
!(collapse (metta (get-state (ref-a)) (Pair $a $a) &self))
!(bind! &s1 (new-state 1))
!(bind! &ss1 (new-state &s1))
!(collapse (let $r (metta (get-state &ss1) (StateMonad $t) &self) ($r $t)))
(: f-num-str (-> Number String))
!(bind! &sf (new-state f-num-str))
!(collapse (let $x (metta (get-state &sf) (-> Number $r) &self) ($x $r)))

; Unmarked expressions in typed cells also bind compound and alias variables.
!(bind! &spu (new-state (mkp 1 "hi")))
!(change-state! &spu (cons-atom mkp (2 "yo")))
(: ref-spu (-> Atom))
(= (ref-spu) &spu)
!(collapse (let $r (metta (get-state &spu) (Pair $a $b) &self) ($r $a $b)))
!(collapse (let $r (metta (get-state &spu) (P $a) &self) ($r $a)))
!(collapse (check-pair (get-state (ref-spu)) "WRONG"))
!(collapse (check-pair (get-state (ref-spu)) 99))

; Polymorphic cells freshen their own type variables and refine from values.
(: u %Undefined%)
!(bind! &sp-part (new-state (mkp 1 u)))
!(change-state! &sp-part (mkp 1 "hi"))
!(collapse (let $r (metta (get-state &sp-part) (Pair $a $b) &self) ($r $a $b)))
(: poly (Box $t))
!(bind! &spoly (new-state poly))
!(collapse (let $r (metta (get-state &spoly) $t &self) ($r $t)))
!(collapse (let $r (metta (get-state &spoly) (Box $t) &self) ($r $t)))

; %Undefined% cells refine from their values; Atom cells keep caller vars open.
!(bind! &sp-undef (new-state u))
!(change-state! &sp-undef (mkp 1 "hi"))
!(collapse (let $r (metta (get-state &sp-undef) (Pair $a $b) &self) ($r $a $b)))
(: xatom Atom)
!(bind! &sp-atom (new-state xatom))
!(change-state! &sp-atom (mkp 1 "hi"))
!(collapse (let $r (metta (get-state &sp-atom) (Pair $a $b) &self) ($r $a $b)))

; Computed references with (StateMonad Atom) and (StateMonad %Undefined%).
(: take-str (-> String Bool))
(= (take-str $x) True)
!(bind! &sa (new-state xatom))
(: ref-sa (-> (StateMonad Atom)))
(= (ref-sa) &sa)
(= (ref-sa-u) &sa)
!(collapse (take-str (get-state (ref-sa))))
!(change-state! &sa 42)
!(collapse (metta (get-state (ref-sa)) String &self))
!(collapse (metta (get-state (ref-sa-u)) String &self))

!(bind! &su (new-state u))
(: ref-su (-> (StateMonad %Undefined%)))
(= (ref-su) &su)
(= (ref-su-u) &su)
!(collapse (take-str (get-state (ref-su))))
!(collapse (take-str (get-state (ref-su-u))))
!(change-state! &su 42)
!(collapse (metta (get-state (ref-su)) String &self))
!(collapse (metta (get-state (ref-su-u)) String &self))

; Concrete mismatched and subtype-only StateMonad references stay rejected.
!(bind! &sn (new-state 10))
(: ref-sn (-> (StateMonad Number)))
(= (ref-sn) &sn)
!(collapse (take-str (get-state (ref-sn))))
(:< Dog Animal)
(: d Dog)
(: take-animal (-> Animal Bool))
(= (take-animal $x) True)
!(bind! &sdog (new-state d))
(: ref-dog (-> (StateMonad Dog)))
(= (ref-dog) &sdog)
!(collapse (take-animal (get-state (ref-dog))))

; Free variable inside a stored value re-evaluates when bound by caller/ref env.
!(collapse (let $s (new-state (late-fv-a $x))
  (let $_ (add-atom &self (= (late-fv-a 1) 42))
    (let $x 1 (pair $x (get-state $s))))))
!(collapse (let $s (new-state (late-fv-b $x))
  (let $_ (add-atom &self (= (late-fv-b 1) 42))
    (get-state (let $x 1 $s)))))
