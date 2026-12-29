; A policy belongs to the reader. A witness describes work, never
; the authority to use an additional axiom.
!(import! &self "../../../lib/lean_check.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (witness:next (Script (cons $step $rest)) $_goal) (Next $step (Script $rest)))
(= (metadata) "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}")
(= (assumption)
   "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}")
(= (ask-for $label)
   ((metadata) (str:concat "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"" (str:concat $label "\"}}"))
    "{\"ie\":0,\"sort\":0}" (assumption)))
(= (valid) ((Step (Sort Zero Zero)) (Proof 0 () ())))
(= (decide-file $policy $name $steps)
   (collapse (check:with-policy $policy (ask-for $name) (Script $steps))))
!(answers "open reports an additional assumption"
  (decide-file "open" "P" (valid)) (Verified 1 (Assuming (("P")))))
!(answers "the standard request declines the additional axiom"
  (decide-file "standard" "P" (valid)) (Declined 0 (AxiomPolicy ("P"))))
!(refused "the declined declaration is not stored"
  (collapse (kernel:constant (kernel:name ("P")))))
!(refused "there is no extra axiom left behind"
  (collapse (match &kernel:assumptions (Assumption $c) $c)))
!(refused "a declined proof cannot close the file" (collapse (kernel:hear End)))
!(answers "sealed declines even an unused axiom"
  (decide-file "sealed" "P" (valid)) (Declined 0 (AxiomPolicy ("P"))))
!(answers "a missing proof of formation is open"
  (decide-file "sealed" "P" ()) (Unproved 0 "axiom" ("P")))
!(answers "a wrong sort is no policy decision"
  (decide-file "standard" "P" ((Step (Sort (Succ Zero) (Succ Zero))) (Proof 0 () ())))
  (Unproved 0 "axiom" ("P")))
!(answers "a witness cannot assert a policy result"
  (decide-file "sealed" "P" ((Barred 1))) (Unproved 0 "axiom" ("P")))
!(answers "a witness cannot change the policy"
  (decide-file "standard" "P" ((Policy "open") (Step (Sort Zero Zero)) (Proof 0 () ())))
  (Unproved 0 "axiom" ("P")))
!(answers "a malformed standard axiom is refused in open mode"
  (decide-file "open" "propext" (valid)) (Refused 0 (assumption)))
!(answers "a malformed standard axiom is refused in standard mode"
  (decide-file "standard" "propext" (valid)) (Refused 0 (assumption)))
!(answers "a malformed standard axiom is refused before a sealed decline"
  (decide-file "sealed" "propext" (valid)) (Refused 0 (assumption)))
!(answers "an unknown policy cannot verify an empty file"
  (collapse (check:with-policy "other" ((metadata)) (Script ()))) (Failed UnknownPolicy))
!(answers "a fresh request starts with no policy from the previous one"
  (decide-file "open" "P" (valid)) (Verified 1 (Assuming (("P")))))

(= (article $label $ext)
   (str:concat (system:entry-directory) (str:concat "/data/" (str:concat $label $ext))))
(= (read-under $policy $label)
   (collapse (check:replay-with $policy (article $label ".ndjson") (article $label ".witnesses"))))
!(answers "a proof with no axioms is allowed under sealed"
  (read-under "sealed" "small") (Verified 8))
!(answers "ordinary choice passes standard"
  (read-under "standard" "choice") (Verified 2))
!(answers "the same witness cannot license choice under sealed"
  (read-under "sealed" "choice") (Declined 1 (AxiomPolicy ("Classical" "choice"))))
!(refused "the declined standard axiom was not published"
  (collapse (kernel:constant (kernel:name ("Classical" "choice")))))
!(holds "the earlier declaration is still present"
  (collapse (let (Constant $_n $_ps $_ty) (kernel:constant (kernel:name ("Nonempty"))) true)))
!(answers "the standard library declarations have their required types"
  (read-under "standard" "axioms") (Verified 13))
!(answers "declaration-only arithmetic still lists extra axioms"
   (decide-file (OpaqueByDeclaration "open") "P" (valid)) (Verified 1 (Assuming (("P")))))
!(answers "the same request cannot admit a forbidden axiom"
   (decide-file (OpaqueByDeclaration "standard") "P" (valid)) (Declined 0 (AxiomPolicy ("P"))))
!(answers "an unknown inner policy is not open"
   (collapse (check:with-policy (OpaqueByDeclaration "other") ((metadata)) (Script ()))) (Failed UnknownPolicy))
!(answers "nesting policy selectors cannot change the active policy"
   (collapse (check:with-policy (OpaqueByDeclaration (OpaqueByDeclaration "open"))
              ((metadata)) (Script ()))) (Failed UnknownPolicy))
!(answers "a witness cannot request declaration-only checking"
   (decide-file "open" "P" ((OpaqueByDeclaration "open") (Step (Sort Zero Zero)) (Proof 0 () ())))
   (Unproved 0 "axiom" ("P")))
!(answers "declaration-only arithmetic still excludes choice under sealed"
   (read-under (OpaqueByDeclaration "sealed") "choice") (Declined 1 (AxiomPolicy ("Classical" "choice"))))
!(answers "a release policy still lists every assumption"
   (decide-file (ByRelease "open") "P" (valid)) (Verified 1 (Assuming (("P")))))
!(answers "a release policy cannot override a sealed theory"
   (decide-file (ByRelease "sealed") "P" (valid)) (Declined 0 (AxiomPolicy ("P"))))
!(answers "conversion and declaration choices preserve the axiom policy"
   (decide-file (ByRelease (OpaqueByDeclaration "standard")) "P" (valid))
   (Declined 0 (AxiomPolicy ("P"))))
!(answers "nested release selectors are invalid"
   (collapse (check:with-policy (ByRelease (ByRelease "open")) ((metadata)) (Script ()))) (Failed UnknownPolicy))
!(answers "the witness cannot alter conversion"
   (decide-file "open" "P" ((ByRelease "open") (Step (Sort Zero Zero)) (Proof 0 () ())))
   (Unproved 0 "axiom" ("P")))
!(answers "the witness cannot invent a policy decline"
   (decide-file (ByRelease "open") "P" ((Restricted ProofMajor)))
   (Unproved 0 "axiom" ("P")))
!(refused "two line numbers do not select one" (collapse (kernel:only (0 1))))
!(refused "a policy stop cannot hide a line" (collapse (kernel:only ((Restricted PowerCount) 0))))
!(refused "a line cannot hide a policy stop" (collapse (kernel:only (0 (Restricted PowerCount)))))
!(summary policy)
