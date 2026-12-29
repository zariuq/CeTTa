; ./cetta --quiet --lang relay benchmarks/relay/proof_syntax.metta
; Record both the generated program and the order of its constructor labels.
; Columns after the profile are sorts, labels, bytes and two SHA-256 digests.
!(import! &self syntax)
(= (measure $name)
   (case (syntax:scheme $name ())
     (((Scheme $id $sorts $labels $program)
       (Read $id (size-atom $sorts) (size-atom $labels) (str:byte-length $program)
          (sha256 $program) (sha256 (source:write atoms (quote (Source (Record $labels)))))))
      ($bad $bad))))
!(measure DependentProofs)
!(measure ExplicitPathsProofs)
!(measure SimpleFunctions)
!(measure Dependent)
!(measure ExplicitPaths)
