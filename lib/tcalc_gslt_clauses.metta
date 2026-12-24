; The fixed clause families of the transform compiler, in the term encoding of docs/tcalc.md,
; section 11: scopes (numbers, lifting, instantiating), lowering, abstracting, collections
; (picking, wrapping, inserting, unwrapping), choice over an instance and a supply, freshness, the moves of a run,
; and, for a language with equations or laws, congruence, typing by its policy, the laws of
; collections, object terms and renamings; and, by the query's choice, the representatives of
; classes modulo the laws of collections and relations backed by allocation.  Imported by
; lib/tcalc_gslt.metta.
;
; Unknowns of a fixed clause are (var 0), (var 1), ...; they are written $0, $1 below only in
; comments.  A clause is (clause RELATION INPUT OUTPUT GOALS).
!(import! &self "tcalc_gslt.metta")
