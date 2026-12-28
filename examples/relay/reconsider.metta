; Reconsidering a conditional intention when a tool changes scope.
; A session binds a capability k and delegates work and recovery to a
; two-field higher-order tool:
;   Delegate(^local. work, ^res. recover)
; Three routes reach Settled:
;   1. Direct: captures outer k inside work (port 0), clean in recover.
;   2. Escrowed: uses local in work, captures outer k inside recover (port 1).
;   3. Hoisted: logs k in the outer session before delegating; both tool
;      fields stay self-contained under local and res.
; A separate Bypass endpoint is reachable only through the direct leak.
!(import! &self guest)
!(bind! &planner "Module Reconsider {
  Theory Planner() {
    Types { Plan; Cap; }
    Terms {
      Request . |- \"request\" : Plan;
      Escrowed . |- \"escrowed\" : Plan;
      Staged . |- \"staged\" : Plan;
      Audited . |- \"audited\" : Plan;
      Settled . |- \"settled\" : Plan;
      Bypass . |- \"bypass\" : Plan;
      Use . c:Cap |- \"use\" c : Plan;
      Log . c:Cap, next:Plan |- \"log\" c next : Plan;
      Session . ^k.body:[Cap -> Plan] |- \"session\" body : Plan;
      Delegate . ^local.work:[Cap -> Plan], ^res.recover:[Cap -> Plan] |- \"delegate\" work recover : Plan;
    }
    Rewrites {
      Direct . |- \"Request\" ~> \"Session\"(^k.\"Delegate\"(^local.\"Use\"(k), ^res.\"Use\"(res)));
      CommitDirect . |- \"Session\"(^k.\"Delegate\"(^local.\"Use\"(k), ^res.\"Use\"(res))) ~> \"Settled\";
      FastBypass . |- \"Session\"(^k.\"Delegate\"(^local.\"Use\"(k), ^res.\"Use\"(res))) ~> \"Bypass\";

      Escrow . |- \"Request\" ~> \"Escrowed\";
      RunEscrow . |- \"Escrowed\" ~> \"Session\"(^k.\"Delegate\"(^local.\"Use\"(local), ^res.\"Log\"(k, \"Use\"(res))));
      CommitEscrow . |- \"Session\"(^k.\"Delegate\"(^local.\"Use\"(local), ^res.\"Log\"(k, \"Use\"(res)))) ~> \"Settled\";

      Stage . |- \"Request\" ~> \"Staged\";
      Audit . |- \"Staged\" ~> \"Audited\";
      Hoist . |- \"Audited\" ~> \"Session\"(^k.\"Log\"(k, \"Delegate\"(^local.\"Use\"(local), ^res.\"Use\"(res))));
      CommitSafe . |- \"Session\"(^k.\"Log\"(k, \"Delegate\"(^local.\"Use\"(local), ^res.\"Use\"(res)))) ~> \"Settled\";
    }
  }
}")

!(bind! &entry (let (Book $b) (guest:book &planner) ($b (Prepare "Planner"))))
(= (pick $job) (let (Prepared $select) &entry ($select $job)))
(= (replay $svc $to $w)
   (let (Guest $id $v $ask) $svc
     ($ask (quote (Proof (Replay $w) "Plan" Request ~>* $to 60000)))))
(= (checked? $svc $to $w)
   (let (Guest $id $v $ask) $svc (== (replay $svc $to $w) (Checked $id))))
(= (same-id? $svc $id)
   (let (Guest $own $v $ask) $svc (== $own $id)))

!(bind! &work-only (pick (quote (Scoped (("Delegate" 0))))))
!(bind! &recover-only (pick (quote (Scoped (("Delegate" 1))))))
!(bind! &isolated (pick (quote (Scoped (("Delegate" 0) ("Delegate" 1))))))

; 1. Start from the permissive intention, then sandbox port 0 (work).
;    The direct plan fails at path state 1; the study reconsiders to the
;    escrowed plan, which passes port 0 isolation but still captures k in port 1.
!(bind! &settled (pick (quote (Study "Plan" Request ~>* Settled))))
!(bind! &pass0 (let (Study $go) &settled ($go (quote (Under () 60000)))))
!(bind! &pass1 (let (Pass $a $k $r $l $w $next) &pass0 ($next (quote (Under (("Delegate" 0)) 60000)))))
!(let* (((Pass (Proved $id0 $w0) $k0 $r0 $l0 $_wk0 $_0) &pass0)
        ((Pass (Proved $id1 $w1) $k1 $r1 $l1 $_wk1 $_1) &pass1))
   (Intention
     (Initial $k0 $r0 $l0 (== $id0 $id1))
     (SandboxedWork $k1 $r1 $l1 (same-id? &work-only $id1) (== $w0 $w1)
       (replay &work-only Settled $w0)
       (checked? &work-only Settled $w1))))

; 2. Tighten scope to isolate port 1 (recover) as well, using a small
;    advance slice so the frontier pauses after learning the port-1 capture.
!(bind! &pause1
   (let (Pass $a $k $r $l $w $next) &pass1
     ($next (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000 1)))))
!(let (Pass $status $k $r $l $wk $paused) &pause1
   (Paused $status $k $r $l $wk ($paused View)))

; 3. Advance the paused frontier in two slices to find the hoisted safe
;    recovery, verify replay under full isolation, and confirm the saved
;    paused continuation was forked without mutating its View.
!(bind! &pause2
   (let (Pass $a $k $r $l $wk $paused) &pause1 ($paused (quote (Advance 1)))))
!(bind! &recovered
   (let (Pass $a $k $r $l $wk $paused) &pause2 ($paused (quote (Advance 10)))))
!(let* (((Pass (Proved $_i0 $w0) $_a0 $_b0 $_c0 $_d0 $_e0) &pass0)
        ((Pass (Proved $_i1 $w1) $_a1 $_b1 $_c1 $_d1 $_e1) &pass1)
        ((Pass $_s1 $_k1 $_r1 $_l1 $_w1 $p1) &pause1)
        ((Pass $s2 $k2 $r2 $l2 $wk2 $p2) &pause2)
        ((Pass (Proved $id-safe $wsafe) $ks $rs $ls $wks $done) &recovered)
        ((Pass (Proved $_id2 $wdirect) $_kd $_rd $_ld $wkd $_nd) ($p1 (quote (Advance 10))))
        ((Pass (Proved $_id3 $wreuse) $kr $rr $lr $wkr $_nr)
           ($done (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000)))))
   (Recovery
     (SecondPause $s2 $k2 $r2 $l2 $wk2 ($p2 View))
     (Found $ks $rs $ls $wks (same-id? &isolated $id-safe) (== $wsafe $wdirect) (== $wks $wkd))
     (SavedView ($p1 View))
     (Replay
       (checked? &isolated Settled $wsafe)
       (replay &isolated Settled $w0)
       (replay &isolated Settled $w1))
     (Reuse $kr $rr $lr $wkr (== $wsafe $wreuse))))

; 4. Fork the same paused continuation under two opposite single-port
;    policies: relaxing port 1 drops only the port-1 cut (recovering Escrowed),
;    while flipping to port 1 only drops only the port-0 cut (recovering Direct).
!(let* (((Pass (Proved $_i0 $w0) $_a0 $_b0 $_c0 $_d0 $_e0) &pass0)
        ((Pass (Proved $_i1 $w1) $_a1 $_b1 $_c1 $_d1 $_e1) &pass1)
        ((Pass $_s1 $_k1 $_r1 $_l1 $_w1 $p1) &pause1)
        ((Pass (Proved $_ib $wb) $kb $rb $lb $_wbk $_nb)
           ($p1 (quote (Under (("Delegate" 0)) 60000))))
        ((Pass (Proved $_ia $wa) $ka $ra $la $_wak $_na)
           ($p1 (quote (Under (("Delegate" 1)) 60000)))))
   (Forks
     (RelaxRecover $kb $rb $lb (== $wb $w1) (checked? &work-only Settled $wb))
     (FlipToRecover $ka $ra $la (== $wa $w0) (checked? &recover-only Settled $wa))))

; 5. Separate the forbidden-only Bypass endpoint from reachable Settled:
;    Bypass survives port-1 isolation (its leak is in port 0), then becomes
;    NotDerived once port 0 is isolated and stays NotDerived under full isolation.
!(let* (((Study $bypass) (pick (quote (Study "Plan" Request ~>* Bypass))))
        ((Pass (Proved $id-b1 $wb1) $k1 $r1 $l1 $_w1 $n1)
           ($bypass (quote (Under (("Delegate" 1)) 60000))))
        ((Pass $res2 $k2 $r2 $l2 $_w2 $n2)
           ($n1 (quote (Under (("Delegate" 0)) 60000))))
        ((Pass $res3 $k3 $r3 $l3 $_w3 $_n3)
           ($n2 (quote (Under (("Delegate" 0) ("Delegate" 1)) 60000)))))
   (Endpoints
     (BypassRecoverOnly $k1 $r1 $l1 (same-id? &recover-only $id-b1)
       (checked? &recover-only Bypass $wb1)
       (replay &work-only Bypass $wb1))
     (BypassWorkIsolated (car-atom $res2) $k2 $r2 $l2)
     (BypassFullIsolated (car-atom $res3) $k3 $r3 $l3)))
