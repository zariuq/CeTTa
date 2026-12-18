; A different conclusion, a program submitted as a certificate, and a
; missing authority are three different reasons for declining a proof.
!(nik:check DTT (PApp "T" (LCons (PApp "C" LNil) (LCons (PApp "Z" LNil) (LCons (PApp "N" LNil) LNil)))) (GProof (GRuleInst "z" LNil) PrNil))
!(nik:check DTT (PApp "T" (LCons (PApp "C" LNil) (LCons (PApp "i" LNil) (LCons (PApp "N" LNil) LNil)))) (GProof (GRuleInst "z" LNil) PrNil))
!(nik:check DTT (PApp "T" (LCons (PApp "C" LNil) (LCons (PApp "Z" LNil) (LCons (PApp "N" LNil) LNil)))) (add-atom &self bad))
!(nik:check other (PApp "T" (LCons (PApp "C" LNil) (LCons (PApp "Z" LNil) (LCons (PApp "N" LNil) LNil)))) (GProof (GRuleInst "z" LNil) PrNil))
!(count (reify (match &self bad yes)))
