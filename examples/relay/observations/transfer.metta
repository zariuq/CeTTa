; Cross-sequence recurrence template learning in Relay.
; Demonstrates provenance, anti-duplicate multi-source support, conservative
; checked specialization into isolated modules via skill/learn, reuse on
; shorter prefixes beyond independent discovery, algebraic agreement vs
; competing forecasts, explicit abstention, honest wrong neighbours, and
; dynamic source withdrawal.

!(import! &self skill)
!(import! &self learn)
!(import! &self image)

; ============================================================================
; 1. Multi-source library construction, provenance & anti-duplicate controls
; ============================================================================
!(bind! &l0 (skill:library-empty))
; Single-source cubic first, plus duplicate ID and aliased duplicate prefix.
!(bind! &obs-c1 (skill:observe-source &l0 cube_a (quote (0 1 8 27 64 125 216 343 512 729)) 4))
!(bind! &l1 (let (Learned $l $id $t $r) &obs-c1 $l))
!(bind! &dup-id (skill:observe-source &l1 cube_a (quote (1 4 19 58 133 256 439 694 1033 1468)) 4))
!(bind! &dup-pref (skill:observe-source &l1 cube_alias (quote (0 1 8 27 64 125 216 343 512 729)) 4))
!(bind! &single-sup (skill:templates &l1 2))

; Observe remaining distinct training sequences across five operator families,
; plus one single-source operator (geom3_only) and one non-affine sequence.
!(bind! &batch (skill:observe-all &l1 (quote (
   (Source cube_b    (1 4 19 58 133 256 439 694 1033 1468))
   (Source arith_a   (2 5 8 11 14 17 20 23))
   (Source arith_b   (10 6 2 -2 -6 -10 -14 -18))
   (Source quad_a    (0 1 4 9 16 25 36 49))
   (Source quad_b    (1 3 7 13 21 31 43 57))
   (Source quad_c    (5 8 17 32 53 80 113 152))
   (Source fib_a     (1 1 2 3 5 8 13 21))
   (Source fib_b     (2 1 3 4 7 11 18 29))
   (Source quart_a   (0 1 16 81 256 625 1296 2401 4096 6561))
   (Source quart_b   (1 4 35 166 517 1256 2599 4810 8201 13132))
   (Source geom3_one (1 3 9 27 81 243 729 2187))
   (Source non_aff   (1 3 2 4 3 6 2 4 1 4 7 11))
   (Source dup_quad  (0 1 4 9 16 25 36 49)))) 4))
!(bind! &lib (let (Batch $l $ok $dup $skip) &batch $l))

!(LibrarySection
   (DuplicateIdRejected (car-atom &dup-id))
   (DuplicatePrefixRejected (car-atom &dup-pref) (index-atom &dup-pref 2))
   (SingleSourceNotSupported &single-sup)
   (BatchCounts (let (Batch $l $ok $dup $skip) &batch (Counts $ok $dup $skip)))
   (SupportedTemplates (skill:templates &lib 2))
   (Geom3Excluded (skill:provenance &lib (Template (3))))
   (QuadProvenance (skill:provenance &lib (Template (-1 2)))))

; ============================================================================
; 2. Reuse on shorter prefixes beyond independent discover + isolated module
; ============================================================================
; 3*n^3 - n + 2: 6-term prefix (order 3 is unreachable by discover since 2*3 >= 6).
!(bind! &short-cube (quote (2 4 24 80 190 372)))
!(bind! &full-cube  (quote (2 4 24 80 190 372 644 1024 1530 2180)))
!(bind! &tr-cube (skill:transfer &lib &short-cube 2 2 4))
!(bind! &hyp-cube (skill:transfer-hypothesis &tr-cube))
!(bind! &hyp-cube-full (skill:admit (skill:fit &full-cube 4)))
!(bind! &proc-cube (skill:prepare &hyp-cube))

; n^4 - 2*n^2 + 3: 8-term prefix (order 4 is unreachable by discover since 2*4 >= 8).
!(bind! &short-quart (quote (3 2 11 66 227 578 1227 2306)))
!(bind! &full-quart  (quote (3 2 11 66 227 578 1227 2306 3971 6402 9803 14402)))
!(bind! &tr-quart (skill:transfer &lib &short-quart 2 3 4))
!(bind! &hyp-quart (skill:transfer-hypothesis &tr-quart))
!(bind! &hyp-quart-full (skill:admit (skill:fit &full-quart 4)))

; Local equation shadowing sequence must never interfere with isolated modules.
(= (sequence $n) (LocalShadow $n))

!(ShortPrefixSection
   (IndepCube6 (skill:fit &short-cube 4))
   (TransferCube6 (case &tr-cube
     (((Transferred $h $t $prov $ag $fc)
       (Result $t $prov $fc
               (map-atom (range-atom 6 10) $i (skill:query $h $i))
               (map-atom (range-atom 6 10) $i (skill:apply &proc-cube $i))
               (== (skill:image $h) (skill:image &hyp-cube-full))))
      ($other $other))))
   (IndepQuart8 (skill:fit &short-quart 4))
   (TransferQuart8 (case &tr-quart
     (((Transferred $h $t $prov $ag $fc)
       (Result $t $prov $fc
               (map-atom (range-atom 8 12) $i (skill:query $h $i))
               (== (skill:image $h) (skill:image &hyp-quart-full))))
      ($other $other))))
   (LocalShadowIntact (sequence 6) (skill:query &hyp-cube 6) (skill:apply &proc-cube 6)))

; ============================================================================
; 3. Nested agreement vs genuinely competing forecasts & explicit abstention
; ============================================================================
; Arithmetic progression (1 3 5 7 9 11) matches (1), (-1 2), and (1 -3 3),
; and all three agree on the exact same infinite continuation -> minimal order (1).
!(bind! &arith-pref (quote (1 3 5 7 9 11)))
!(bind! &tr-arith (skill:transfer &lib &arith-pref 2 2 4))
!(bind! &hyp-arith-indep (skill:admit (skill:fit &arith-pref 4)))

; Ambiguous 4-term prefix (1 2 4 7) at min-checks=1:
;   (Template (1 1))  -> c0=1, forecast (12 20 33)
;   (Template (-1 2)) -> c0=1, forecast (11 16 22)
!(bind! &ambig4 (quote (1 2 4 7)))
!(bind! &comp4 (skill:transfer &lib &ambig4 2 1 3))
!(bind! &resolve-quad (skill:transfer &lib (quote (1 2 4 7 11)) 2 2 3))
!(bind! &resolve-fib  (skill:transfer &lib (quote (1 2 4 7 12)) 2 2 3))

; Primes match no learned template -> explicit abstention.
!(bind! &abstain-primes (skill:transfer &lib (quote (2 3 5 7 11 13 17 19)) 2 2 4))

!(CompetitionSection
   (NestedAgreement (case &tr-arith
     (((Transferred $h $t $prov $ag $fc)
       (Agreed $t $prov (size-atom $ag) $fc (== (skill:image $h) (skill:image &hyp-arith-indep))))
      ($other $other))))
   (CompetingPrefix &comp4)
   (ResolvedToQuad (case &resolve-quad
     (((Transferred $h $t $prov $ag $fc) (Resolved $t $fc)) ($o $o))))
   (ResolvedToFib (case &resolve-fib
     (((Transferred $h $t $prov $ag $fc) (Resolved $t $fc)) ($o $o))))
   (AbstainPrimes &abstain-primes))

; ============================================================================
; 4. Honest wrong neighbours & conservative discover-or-transfer comparison
; ============================================================================
; Wrong neighbour 1: prefix matches quadratic n^2, true next value is 37 != 36.
!(bind! &wn-quad (skill:transfer &lib (quote (0 1 4 9 16 25)) 2 2 2))
; Wrong neighbour 2: prefix matches cubic n^3, true next value is 217 != 216.
!(bind! &wn-cube (skill:transfer &lib (quote (0 1 8 27 64 125)) 2 2 2))
; Missing-operator sequence: a_{n+1} = 1 + 2*a_n (operator (2) is not in &lib).
; Pure transfer honestly abstains while direct discover and discover-or-transfer succeed.
!(bind! &mersenne (quote (1 3 7 15 31 63)))

!(WrongNeighbourSection
   (WrongQuadRevise (skill:revise (skill:transfer-hypothesis &wn-quad) 37))
   (WrongCubeRevise (skill:revise (skill:transfer-hypothesis &wn-cube) 217))
   (PureTransferMissingOp (skill:transfer &lib &mersenne 2 2 3))
   (CombinedDirect (case (skill:discover-or-transfer &lib &mersenne 4 2 2 3)
     (((Direct $h $fc) (DirectOk $fc)) ($o $o))))
   (CombinedTransfer (case (skill:discover-or-transfer &lib &short-cube 4 2 2 4)
     (((Transferred $h $t $prov $ag $fc) (TransferOk $t $fc)) ($o $o)))))

; ============================================================================
; 5. Dynamic withdrawal of supporting sources & live provenance updates
; ============================================================================
!(bind! &wd-cube (skill:withdraw-source &lib cube_a))
!(bind! &lib-no-cubea (let (Withdrew $l $id) &wd-cube $l))
!(bind! &wd-cube-again (skill:withdraw-source &lib-no-cubea cube_a))
!(bind! &readd-withdrawn (skill:observe-source &lib-no-cubea cube_a (quote (2 5 20 59 134 257 440 695 1034 1469)) 4))

!(bind! &lib-no-quada (let (Withdrew $l $id) (skill:withdraw-source &lib-no-cubea quad_a) $l))
!(bind! &lib-no-fiba  (let (Withdrew $l $id) (skill:withdraw-source &lib-no-quada fib_a) $l))

!(WithdrawalSection
   (CubeProvAfterWithdraw (skill:provenance &lib-no-cubea (Template (1 -3 3))))
   (CubeAbstainsAfterWithdraw (skill:transfer &lib-no-cubea &short-cube 2 2 4))
   (WithdrawTwice (car-atom &wd-cube-again))
   (ReaddWithdrawnId (car-atom &readd-withdrawn))
   (QuadProvSurvives (skill:provenance &lib-no-quada (Template (-1 2))))
   (QuadStillTransfers (case (skill:transfer &lib-no-quada (quote (2 5 10 17 26 37)) 2 2 3)
     (((Transferred $h $t $prov $ag $fc) (Survived $t $prov $fc)) ($o $o))))
   (CompetitionClearsOnWithdraw (case (skill:transfer &lib-no-fiba &ambig4 2 1 3)
     (((Transferred $h $t $prov $ag $fc) (ResolvedByWithdraw $t $prov $fc)) ($o $o)))))

; ============================================================================
; 6. Malformed, forged-library & open-variable non-mutation controls
; ============================================================================
!(RefusalSection
   (InvalidMinSupport (skill:templates &lib 1) (skill:transfer &lib &short-cube 1 2 4))
   (InvalidMinChecks (skill:specialize-template (Template (1)) &arith-pref 0)
                     (skill:transfer &lib &short-cube 2 0 4))
   (InvalidHorizon (skill:transfer &lib &short-cube 2 2 0))
   (NonExactFloat (skill:observe-source &lib bad_f (quote (1 2.5 4 5.5)) 2)
                  (skill:transfer &lib (quote (1 2.5 4 5.5)) 2 1 2))
   (ForgedDupId (skill:templates (Library (
     (Support d1 (1 2 3 4 5 6) (Recurrence (1) (1 1)) (Template (1)))
     (Support d1 (2 3 4 5 6 7) (Recurrence (2) (1 1)) (Template (1)))) ()) 2))
   (ForgedDupPref (skill:templates (Library (
     (Support d1 (1 2 3 4 5 6) (Recurrence (1) (1 1)) (Template (1)))
     (Support d2 (1 2 3 4 5 6) (Recurrence (1) (1 1)) (Template (1)))) ()) 2))
   (ForgedBadCert (skill:templates (Library (
     (Support d1 (1 2 3 99 5 6) (Recurrence (1) (1 1)) (Template (1)))
     (Support d2 (2 3 4 5 6 7) (Recurrence (2) (1 1)) (Template (1)))) ()) 2))
   (ForgedBadWeights (skill:templates (Library (
     (Support d1 (1 2 3 4 5 6) (Recurrence (1) (1 1)) (Template (2)))
     (Support d2 (2 3 4 5 6 7) (Recurrence (2) (1 1)) (Template (2)))) ()) 2))
   (ForgedBankSharedIds
     (skill:transfer-from (quote (TemplateBank 2 (
       (Supported (Template (1)) 2 (a b))
       (Supported (Template (2)) 2 (a b))))) (quote (1 2 3 4 5 6)) 2 2))
   (ForgedBankDupTmpl
     (skill:transfer-from (quote (TemplateBank 2 (
       (Supported (Template (1)) 2 (a b))
       (Supported (Template (1)) 2 (c d))))) (quote (1 2 3 4 5 6)) 2 2))
   (OpenVarNonMut
     (let $r (skill:observe-source &lib $ov1 (quote (1 2 3 4)) 2) (Pair (get-metatype $ov1) $r))
     (let $r (skill:withdraw-source &lib $ov2) (Pair (get-metatype $ov2) $r))
     (let $r (skill:transfer &lib $ov3 2 2 4) (Pair (get-metatype $ov3) $r))
     (let $r (skill:discover-or-transfer &lib (quote (1 2 3 4)) 2 $ov4 2 4) (Pair (get-metatype $ov4) $r))
     (let $r (skill:record-checked &lib rc_open (quote (1 2 3 4)) $ov5) (Pair (get-metatype $ov5) $r))
     (let $r (skill:transfer-hypothesis $ov6) (Pair (get-metatype $ov6) $r))))
