; A path explains one choice. The receiver also needs to account
; for the choices that the compiler left out.
!(import! &self cover)
!(import! &self relay (reverse))
!(import! &self policy (pass veto))
!(import! &self frontier)
!(include "second_opinion.metta")

!(bind! &ss (local-session))
!(bind! &paper (cover:build &schema &ss))
!(let (Article $ps $cs) &paper
   (map-atom $cs (Cut $p $as) (Cut (car-atom $p) (size-atom $as))))
!(car-atom (cover:verify &schema &ss &paper))
!(== (cover:compile lab &ss &paper) (frontier:compile lab &ss))

; Keep genuine paths but lose an answer.
!(bind! &short (let (Article $ps $cs) &paper (Article (cdr-atom $ps) $cs)))
!(let (Article $ps $cs) &short (car-atom (frontier:verify &ss $ps)))
!(cover:verify &schema &ss &short)

; The receiver must justify a child before it can cite that child.
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps (reverse $cs))))

; Test the disputed case. Inspection alone issues no permissions.
!(bind! &w (world:new (quote ((Start lab) (Reply lab zero veto) (Reply lab (succ zero) pass)))))
!(car-atom (cover:grant &w lab &ss &short))
!(world:facts &w)
!(bind! &permit-plan (cover:grant &w lab &ss &paper))
!(let (Offers $t) (propose &permit-plan) (commit &permit-plan $t))
!(world:facts &w)
