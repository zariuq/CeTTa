; Read the packet as a record. The destination, claim and allowance
; come from this receiver. Both profiles include the shared rules.
!(import! &self theory)
!(import! &self article)
!(bind! &good (quote (has (proof:AtHome (proof:Initial Here)) zero Nat)))
!(bind! &bad (quote (has (proof:AtHome (proof:Initial Here)) zero Bool)))
!(bind! &under (quote (has (fn x Nat (fn y Bool x)) (Pi x Nat (Pi y Bool Nat)))))
!(bind! &swapped (quote (has (fn x Nat (fn y Bool y)) (Pi x Nat (Pi y Bool Nat)))))
!(bind! &wires (source:read metta (document:text &source)))
!(theory:check Dependent (quote (has zero Nat)) 5000)
!(article:certify Dependent (quote (has zero Nat)) 5000)
!(theory:check DependentProofs &bad 5000)
!(let (Source (Record (Witnesses $p $other))) &wires
  (EvidenceChecks
    (theory:replay DependentProofs &good $p 5000)
    (theory:replay DependentProofs &bad $p 5000)
    (theory:replay ExplicitPathsProofs &good $p 5000)
    (theory:replay DependentProofs &good $p 1)
    (theory:replay DependentProofs &good (quote (derivation)) 5000)
    (article:usage DependentProofs &good $p 5000)))
!(let (Source (Record (Witnesses $other $p))) &wires
   (UnderChecks
     (theory:replay Dependent &under $p 60000)
     (theory:replay Dependent &swapped $p 60000)
     (theory:replay ExplicitPaths &under $p 60000)
     (let (Certified $page $full) (article:export Dependent &under $p 60000)
       (theory:check $page $full 60000))))
!(let* (($q (quote (checks (fn p (Id (Sort 0) Nat Nat) p)
          (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 1) Nat Nat)))))
        ((Derived $name $claim $w) (theory:derive Dependent $q 150000)))
   (Local (theory:replay Dependent $q $w 150000)
          (theory:replay ExplicitPaths $q $w 150000)))

; Change only the conclusion of Initial in a private copy of the running
; Transform rules. The reader for the question stays fixed.
!(import-as! &self transform-checker current)
!(import! &self syntax)
!(import! &self guest)
!(bind! &prog (let (Image $_ $p) (current:image DependentProofs) $p))
!(bind! &prep (let (Ready $f) (syntax:goals DependentProofs) $f))
(= (inspect $p $q)
 (let* (((Goal $page $job) (&prep (quote (For $q 5000))))
        ($reply (guest:replies $p (Goal $page $job) 5000)))
   $reply))
!(inspect &prog &good)
!(inspect &prog &bad)
(= (alter $row)
  (if (== (size-atom (str:split "(transform \"Initial\" " $row)) 2)
      (str:join "(\"Zero\") (\"Bool\")" (str:split "(\"Zero\") (\"Nat\")" $row))
      $row))
!(bind! &other (str:join "\n" (map-atom (str:split "\n" &prog) $row (alter $row))))
!(size-atom (filter-atom (str:split "\n" &prog) $line
    (not (== $line (alter $line)))))
!(size-atom (filter-atom (str:split "\n" &prog) $line
    (not (or (== $line "") (or (str:starts-with $line "(step ") (or (str:starts-with $line "(native-binder ") (str:starts-with $line "(transform ")))))))
!(inspect &other &good)
!(inspect &other &bad)
