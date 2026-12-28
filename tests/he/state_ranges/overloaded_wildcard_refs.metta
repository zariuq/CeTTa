; Overloaded computed state references whose signatures include wildcard
; StateMonad parameters (Atom or %Undefined%) preserve first-applicable
; overload selection without losing wildcard formals or bypassing mismatches.

(: xatom Atom)
(: u %Undefined%)
(: Pair (-> Type Type Type))
!(bind! &sa (new-state xatom))
!(bind! &su (new-state u))
!(bind! &snum (new-state 42))
!(bind! &sstr (new-state "hi"))

; Wildcard StateMonad overload declared first (Atom and %Undefined%).
(: ref-ov-an (-> (StateMonad Atom)))
(: ref-ov-an (-> (StateMonad Number)))
(= (ref-ov-an) &sa)
(: ref-ov-un (-> (StateMonad %Undefined%)))
(: ref-ov-un (-> (StateMonad Number)))
(= (ref-ov-un) &su)
!(collapse (metta (get-state (ref-ov-an)) String &self))
!(collapse (metta (get-state (ref-ov-an)) Number &self))
!(collapse (metta (get-state (ref-ov-an)) %Undefined% &self))
!(collapse (metta (get-state (ref-ov-an)) (Pair $a $b) &self))
!(collapse (metta (get-state (ref-ov-un)) String &self))
!(collapse (metta (get-state (ref-ov-un)) Number &self))

; Reversed overload order: concrete Number before Atom / %Undefined%.
(: ref-ov-na (-> (StateMonad Number)))
(: ref-ov-na (-> (StateMonad Atom)))
(= (ref-ov-na) &sa)
(: ref-ov-nu (-> (StateMonad Number)))
(: ref-ov-nu (-> (StateMonad %Undefined%)))
(= (ref-ov-nu) &su)
(: ref-ov-nu-str (-> (StateMonad Number)))
(: ref-ov-nu-str (-> (StateMonad %Undefined%)))
(= (ref-ov-nu-str) &sstr)
!(collapse (metta (get-state (ref-ov-na)) String &self))
!(collapse (metta (get-state (ref-ov-na)) Number &self))
!(collapse (metta (get-state (ref-ov-nu)) String &self))
!(collapse (metta (get-state (ref-ov-nu-str)) Number &self))

; Parametric overload and non-StateMonad overload mixed with wildcard StateMonad.
(: ref-p (-> Number (StateMonad Atom)))
(: ref-p (-> Number (StateMonad Number)))
(= (ref-p 1) &sa)
(: ref-mix (-> Bool))
(: ref-mix (-> (StateMonad Atom)))
(: ref-mix (-> (StateMonad Number)))
(= (ref-mix) &sa)
!(collapse (metta (get-state (ref-p 1)) String &self))
!(collapse (metta (get-state (ref-p 1)) Number &self))
!(collapse (metta (get-state (ref-mix)) String &self))
!(collapse (metta (get-state (ref-mix)) Number &self))

; Negative examples: concrete state under Atom-first overload, non-wildcard
; overloads, and polymorphic StateMonad overloads remain rejected as required.
(: ref-ov-an-num (-> (StateMonad Atom)))
(: ref-ov-an-num (-> (StateMonad Number)))
(= (ref-ov-an-num) &snum)
!(collapse (metta (get-state (ref-ov-an-num)) String &self))
!(collapse (metta (get-state (ref-ov-an-num)) Number &self))

(: ref-ov-ns (-> (StateMonad Number)))
(: ref-ov-ns (-> (StateMonad String)))
(= (ref-ov-ns) &snum)
!(collapse (metta (get-state (ref-ov-ns)) Bool &self))
!(collapse (metta (get-state (ref-ov-ns)) Number &self))
!(collapse (metta (get-state (ref-ov-ns)) String &self))

(: ref-ov-ns-str (-> (StateMonad Number)))
(: ref-ov-ns-str (-> (StateMonad String)))
(= (ref-ov-ns-str) &sstr)
!(collapse (metta (get-state (ref-ov-ns-str)) Bool &self))
!(collapse (metta (get-state (ref-ov-ns-str)) Number &self))
!(collapse (metta (get-state (ref-ov-ns-str)) String &self))
!(collapse (metta (get-state (ref-ov-ns-str)) %Undefined% &self))

(: ref-ov-poly (-> (StateMonad $a)))
(: ref-ov-poly (-> (StateMonad Number)))
(= (ref-ov-poly) &sa)
!(collapse (metta (get-state (ref-ov-poly)) String &self))
!(collapse (metta (get-state (ref-ov-poly)) Number &self))
