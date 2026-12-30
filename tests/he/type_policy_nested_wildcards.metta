; `%Undefined%` acts as an independent wildcard at every depth and on both
; sides in HE type matching, including `match-types` and `metta`, whereas
; nested `Atom` stays concrete (`(Box Atom)` does not fit `(Box Number)`).
(: pcg-box-unknown (Box %Undefined%))
(: pcg-box-number (Box Number))
(: pcg-box-atom (Box Atom))
(: pcg-deep-unknown (Box (Box %Undefined%)))

(: pcg-box-identity (-> (Box %Undefined%) Atom))
(= (pcg-box-identity $x) $x)
!(pcg-box-identity pcg-box-unknown)
!(pcg-box-identity pcg-box-number)

(: pcg-number-box (-> (Box Number) Atom))
(= (pcg-number-box $x) $x)
!(pcg-number-box pcg-box-unknown)

(: pcg-open-noeq (-> (Box Number) Atom))
!(let $x pcg-box-unknown (pcg-open-noeq $x))
!(pcg-open-noeq pcg-box-unknown)

(: pcg-same (-> $t $t Atom))
(= (pcg-same $x $y) accepted)
!(pcg-same pcg-box-unknown pcg-box-number)

(: pcg-deep-box (-> (Box (Box Number)) Atom))
(= (pcg-deep-box $x) $x)
!(pcg-deep-box pcg-deep-unknown)

!(match-types (Box %Undefined%) (Box Number) yes no)
!(metta pcg-box-unknown (Box Number) &self)

; Negative control: nested Atom is not a wildcard.
!(pcg-number-box pcg-box-atom)
