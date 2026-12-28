; Attach observations to two edges without changing the route query.
; Inspect the combined evidence and each occurrence separately.

!(import! &self relay (answers))
!(import! &self metadata)

; Ordinary Relay Space queries — completely blind to metadata channels.
(= (q-edges $s) (match $s (edge $u $v) (Edge $u $v)))
(= (q-paths $s) (match $s (, (edge $a $b) (edge $b $c)) (Path $a $b $c)))
(= (q-routes $s) (match $s (route $dir $st) (route $dir $st)))

; 1. Ordinary Relay Space matching unaffected by attached/updated metadata
!(bind! &s1 (metadata:new))
!(bind! &sp1 (metadata:space &s1))
!(bind! &e-ab (quote (edge a b)))
!(bind! &e-bc (quote (edge b c)))

!(bind! &ins-ab1 (metadata:insert &s1 &e-ab ()))
!(bind! &ins-bc1 (metadata:insert &s1 &e-bc ()))
!(bind! &match-bare-before (sort-atom (answers (quote (q-edges &sp1)))))
!(bind! &join-bare-before  (sort-atom (answers (quote (q-paths &sp1)))))

; Attach all 6 channels onto OccId 1 and OccId 2 — bare Space stays unchanged.
!(bind! &u1 (metadata:set-occ-channel &s1 (OccId 1) cost (Cost 7)))
!(bind! &u2 (metadata:set-occ-channel &s1 (OccId 1) provenance (Provenance (survey-1))))
!(bind! &u3 (metadata:set-occ-channel &s1 (OccId 1) attention (Attention 5 2)))
!(bind! &u4 (metadata:set-occ-channel &s1 (OccId 1) origin (Origin north-team lidar)))
!(bind! &u5 (metadata:set-occ-channel &s1 (OccId 1) permissions (Perm (read share))))
!(bind! &u6 (metadata:set-occ-channel &s1 (OccId 1) evidence
   (Evidence (quote ((Report r-ab1 (edge a b) (Given s-a) (STV 3/4 1/2)))))))
!(bind! &u7 (metadata:set-occ-channel &s1 (OccId 2) cost (Cost 3)))

!(bind! &match-bare-after (sort-atom (answers (quote (q-edges &sp1)))))
!(bind! &join-bare-after  (sort-atom (answers (quote (q-paths &sp1)))))

!(IdentitySpaceSection
   (Laws (metadata:laws))
   (KnownCost (metadata:valid-channel? cost (Cost 1/2)) (metadata:valid-channel? cost (Cost -1)))
   (SecondEdge (metadata:occurrences &s1 &e-bc) (metadata:occ-channels &s1 (OccId 2)))
   (BareMatchUnchanged (== &match-bare-before &match-bare-after) &match-bare-after)
   (BareJoinUnchanged  (== &join-bare-before &join-bare-after) &join-bare-after)
   (OptInAnnotated     (metadata:annotate-matches &s1 (quote ((edge a b) (edge b c))) cost))
   (SyncStatus         (metadata:audit-sync &s1)))

; 2. Atom vs occurrence distinction: repeated copies, updates, retract, replace
!(bind! &s2 (metadata:new))
!(bind! &sp2 (metadata:space &s2))
!(bind! &r-nc (quote (route north clear)))
!(bind! &r-ni (quote (route north icy)))

; Two distinct occurrences of the same atom (route north clear).
!(bind! &o1 (metadata:insert &s2 &r-nc (quote (
   (evidence (Evidence ((Report west (route north clear) (Given a) (STV 3/4 1/2)))))
   (cost (Cost 6))
   (provenance (Provenance (map-rule)))
   (attention (Attention 9 2))
   (origin (Origin scout-a radio-1))
   (permissions (Perm (read share)))))))
!(bind! &o2 (metadata:insert &s2 &r-nc (quote (
   (evidence (Evidence ((Report east (route north clear) (Given b) (STV 1 1/2))
                        (Report bridge (route north clear) (Both (Given a) (Given b)) (STV 1/10 3/5)))))
   (cost (Cost 2))
   (provenance (Provenance (radar-rule map-rule)))
   (attention (Attention 3 7))
   (origin (Origin scout-b radar-2))
   (permissions (Perm (read)))))))

; Direct atom-level channel persists independently of any single occurrence.
!(bind! &atom-note (metadata:set-atom-channel &s2 &r-nc provenance (Provenance (canonical-atlas))))

!(bind! &bag-two    (answers (quote (q-routes &sp2))))
!(bind! &occ1-cost0 (metadata:occ-channel &s2 (OccId 1) cost))
!(bind! &occ2-cost0 (metadata:occ-channel &s2 (OccId 2) cost))
!(bind! &atom-ch0   (metadata:atom-channels &s2 &r-nc))

; Updating OccId 1 changes ONLY OccId 1, leaves OccId 2 intact, updates atom merge.
!(bind! &upd-o1     (metadata:set-occ-channel &s2 (OccId 1) cost (Cost 4)))
!(bind! &occ1-cost1 (metadata:occ-channel &s2 (OccId 1) cost))
!(bind! &occ2-cost1 (metadata:occ-channel &s2 (OccId 2) cost))
!(bind! &atom-cost1 (metadata:atom-channel &s2 &r-nc cost))

; Retracting OccId 2 removes 1 bare copy from $facts and recalculates atom channels!
!(bind! &ret-o2     (metadata:retract-occ &s2 (OccId 2)))
!(bind! &bag-one    (answers (quote (q-routes &sp2))))
!(bind! &occ2-after (metadata:occ-channel &s2 (OccId 2) cost))
!(bind! &atom-cost2 (metadata:atom-channel &s2 &r-nc cost))
!(bind! &atom-perm2 (metadata:atom-channel &s2 &r-nc permissions))
!(bind! &atom-prov2 (metadata:atom-channel &s2 &r-nc provenance))
!(bind! &ev-after-ret (metadata:evidence-at &s2 &r-nc 800 (quote (a b))))

; Replacing OccId 1 with (route north icy) retires OccId 1 and mints fresh OccId 3
; without silently leaking stale channels onto the new identity.
!(bind! &rep-o1     (metadata:replace-occ &s2 (OccId 1) &r-ni (quote ((cost (Cost 11)) (origin (Origin scout-c weather-3))))))
!(bind! &bag-rep    (answers (quote (q-routes &sp2))))
!(bind! &old-live   (metadata:live-count &s2 &r-nc))
!(bind! &old-all    (metadata:all-occurrences &s2 &r-nc))
!(bind! &old-prov   (metadata:atom-channel &s2 &r-nc provenance))
!(bind! &new-ch     (metadata:atom-channels &s2 &r-ni))

!(AtomVsOccurrenceSection
   (BagTwoCount (size-atom &bag-two))
   (OccCostsBefore &occ1-cost0 &occ2-cost0)
   (AtomChannelsTwo &atom-ch0)
   (OccCostsAfterUpdate &occ1-cost1 &occ2-cost1 &atom-cost1)
   (RetractResult &ret-o2 (size-atom &bag-one) &occ2-after)
   (AfterRetractRecalc &atom-cost2 &atom-perm2 &atom-prov2 &ev-after-ret)
   (ReplaceResult &rep-o1 &bag-rep &old-live &old-all &old-prov &new-ch))

; 3. Declared merge laws & evidence source overlap (no double-counting)
!(bind! &ev-w  (quote (Evidence ((Report west (route north clear) (Given a) (STV 3/4 1/2))))))
!(bind! &ev-e  (quote (Evidence ((Report east (route north clear) (Given b) (STV 1 1/2))))))
!(bind! &ev-br (quote (Evidence ((Report bridge (route north clear) (Both (Given a) (Given b)) (STV 1/10 3/5))))))
!(bind! &ev-clash (quote (Evidence ((Report west (route north clear) (Given a) (STV 1/4 1/2))))))

!(bind! &s3 (metadata:new))
!(bind! &t-ov (quote (route north clear)))
!(bind! &t-tie (quote (signal lamp on)))
!(bind! &i3a (metadata:insert &s3 &t-ov (quote ((evidence (Evidence ((Report west (route north clear) (Given a) (STV 3/4 1/2))
                                                                     (Report bridge (route north clear) (Both (Given a) (Given b)) (STV 1/10 3/5)))))))))
!(bind! &i3b (metadata:insert &s3 &t-ov (quote ((evidence (Evidence ((Report east (route north clear) (Given b) (STV 1 1/2))
                                                                     (Report west (route north clear) (Given a) (STV 3/4 1/2)))))))))
!(bind! &i3c (metadata:insert &s3 &t-tie (quote ((evidence (Evidence ((Report light (signal lamp on) (Given s1) (STV 1 1/2)))))))))
!(bind! &i3d (metadata:insert &s3 &t-tie (quote ((evidence (Evidence ((Report dark  (signal lamp on) (Given s1) (STV 0 1/2)))))))))

!(ChannelMergeLawsSection
   (EvComm     (== (metadata:merge-channel evidence &ev-w &ev-e) (metadata:merge-channel evidence &ev-e &ev-w)))
   (EvIdem     (== (metadata:merge-channel evidence &ev-w &ev-w) (Ok &ev-w)))
   (EvClash    (metadata:merge-channel evidence &ev-w &ev-clash))
   (EvDisjoint (metadata:evidence-at &s3 &t-ov 800 (quote (a b))))
   (EvCutA     (metadata:evidence-at &s3 &t-ov 800 (quote (a))))
   (EvCutNone  (metadata:evidence-at &s3 &t-ov 800 ()))
   (EvTies     (metadata:evidence-at &s3 &t-tie 800 (quote (s1))))
   (CostLaws   (metadata:merge-channel cost (Cost 7) (Cost 3))
               (== (metadata:merge-channel cost (Cost 7) (Cost 3)) (metadata:merge-channel cost (Cost 3) (Cost 7)))
               (== (metadata:merge-channel cost (Cost 4) (Cost 4)) (Ok (Cost 4))))
   (ProvLaws   (metadata:merge-channel provenance (Provenance (b a)) (Provenance (c a))))
   (AttnLaws   (metadata:merge-channel attention (Attention 9 2) (Attention 3 8))
               (== (metadata:merge-channel attention (Attention 9 2) (Attention 3 8))
                   (metadata:merge-channel attention (Attention 3 8) (Attention 9 2))))
   (OrigLaws   (metadata:merge-channel origin (Origin a x) (Origin b y)))
   (PermLaws   (metadata:merge-channel permissions (Perm (read share annotate)) (Perm (read retract)))))

; 4. Two minds merge spaces with overlapping evidence & asymmetric permissions
!(bind! &mind-a (metadata:new))
!(bind! &mind-b (metadata:new))
!(bind! &m-a1 (metadata:insert &mind-a &r-nc (quote (
   (evidence (Evidence ((Report west (route north clear) (Given a) (STV 3/4 1/2))
                        (Report bridge (route north clear) (Both (Given a) (Given b)) (STV 1/10 3/5)))))
   (cost (Cost 5))
   (provenance (Provenance (path-west)))
   (attention (Attention 8 3))
   (origin (Origin mind-a log-1))
   (permissions (Perm (read share)))))))
!(bind! &m-b1 (metadata:insert &mind-b &r-nc (quote (
   (evidence (Evidence ((Report east (route north clear) (Given b) (STV 1 1/2)))))
   (cost (Cost 3))
   (provenance (Provenance (path-east)))
   (attention (Attention 2 9))
   (origin (Origin mind-b log-2))
   (permissions (Perm (read)))))))
!(bind! &m-b2 (metadata:insert &mind-b &e-bc (quote (
   (cost (Cost 1))
   (origin (Origin mind-b log-3))
   (permissions (Perm (read share)))))))

!(bind! &merged-ab (metadata:merge-stores &mind-a &mind-b))
!(bind! &merged-ba (metadata:merge-stores &mind-b &mind-a))

!(MultiMindMergeSection
   (MergedChannelsAB (metadata:atom-channels &merged-ab &r-nc))
   (MergedEvidenceAB (metadata:evidence-at &merged-ab &r-nc 800 (quote (a b))))
   (MergeCommChannels (== (metadata:atom-channels &merged-ab &r-nc) (metadata:atom-channels &merged-ba &r-nc)))
   (MergeCommBareBag  (== (sort-atom (answers (quote (q-routes (metadata:space &merged-ab)))))
                          (sort-atom (answers (quote (q-routes (metadata:space &merged-ba)))))))
   (MindAUnchanged    (metadata:atom-channel &mind-a &r-nc permissions) (metadata:live-count &mind-a &r-nc))
   (MindBUnchanged    (metadata:atom-channel &mind-b &r-nc permissions) (metadata:live-count &mind-b &r-nc)))

; 5. Capability-gated access: never create authority from facts or metadata
!(bind! &s5 (metadata:new))
!(bind! &ins5a (metadata:insert &s5 &r-nc (quote (
   (evidence (Evidence ((Report high (route north clear) (Given a) (STV 99/100 9/10)))))
   (cost (Cost 1))
   (attention (Attention 999 999))
   (origin (Origin planner core))
   (permissions (Perm (read share)))))))
; Storing a fact claiming authority in the bare Space creates ZERO authority!
!(bind! &ins5-fake (metadata:insert &s5 (quote (Grant share (route north clear))) (quote ((permissions (Perm (read share)))))))

!(bind! &gate5 (metadata:open-gate &s5 (quote (read share))))
!(bind! &g-read (metadata:grant-read &gate5))
!(bind! &g-share (metadata:grant-share &gate5 &r-nc))

; Without a real grant (passing metadata or a fact), access is Denied!
!(bind! &deny-meta-read  (metadata:authorized-read &gate5 (Perm (read)) &r-nc cost))
!(bind! &deny-fact-share (metadata:propose-share &gate5 (quote (Grant share (route north clear))) &r-nc))
!(bind! &deny-wrong-role (metadata:propose-share &gate5 &g-read &r-nc))

; Persistent read works and does not invalidate a pending share proposal!
!(bind! &prop-sh1 (metadata:propose-share &gate5 &g-share &r-nc))
!(bind! &ok-read1 (metadata:authorized-read &gate5 &g-read &r-nc cost))

; Narrowing permissions after propose-share blocks commit-share without spending token!
!(bind! &ins5-restrict (metadata:insert &s5 &r-nc (quote ((permissions (Perm (read)))))))
!(bind! &deny-narrow-commit (metadata:commit-share &gate5 &g-share &prop-sh1))

; Retracting the restricting occurrence restores share permission -> commit succeeds!
!(bind! &ret5-restrict (metadata:retract-occ &s5 (OccId 3)))
!(bind! &ok-commit-sh (metadata:commit-share &gate5 &g-share &prop-sh1))
!(bind! &deny-replay-sh (metadata:commit-share &gate5 &g-share &prop-sh1))

; Revoking the read grant denies reads even while (Perm (read share)) stays intact!
!(bind! &rev5-read (metadata:revoke-grant &gate5 &g-read))
!(bind! &deny-after-revoke (metadata:authorized-read &gate5 &g-read &r-nc cost))

; Merged two-mind store narrowed permissions to (Perm (read)): even a real share grant is denied!
!(bind! &gate-ab (metadata:open-gate &merged-ab (quote (read share))))
!(bind! &g-ab-read (metadata:grant-read &gate-ab))
!(bind! &g-ab-share (metadata:grant-share &gate-ab &r-nc))
!(bind! &ab-read-ok (metadata:authorized-read &gate-ab &g-ab-read &r-nc cost))
!(bind! &ab-share-denied (metadata:propose-share &gate-ab &g-ab-share &r-nc))

!(NoAuthorityFromFactsSection
   (DenyWithoutGrant &deny-meta-read &deny-fact-share &deny-wrong-role)
   (PersistentReadOk &ok-read1)
   (NarrowedPostProposal &deny-narrow-commit)
   (CommitAfterRestore (car-atom &ok-commit-sh) &deny-replay-sh)
   (RevokeBlocksRead &rev5-read &deny-after-revoke)
   (MergedPermissionsEnforced &ab-read-ok &ab-share-denied))

; 6. Wrong neighbours, external drift detection, unresolved & open-var safety
!(bind! &s6 (metadata:new))
!(bind! &i6 (metadata:insert &s6 &e-ab (quote ((cost (Cost 2))))))
; External bypass add-atom outside the API is honestly detected by audit-sync!
!(bind! &sp6 (metadata:space &s6))
!(bind! &bypass (add-atom &sp6 (quote (rogue fact))))
!(bind! &drift6 (metadata:audit-sync &s6))

!(WrongNeighboursAndOpenSection
   (NegCost      (metadata:normalize-channel cost (Cost -1)))
   (BadStv       (metadata:normalize-channel evidence (Evidence (quote ((Report r1 (edge a b) (Given a) (STV 1/2 1)))))))
   (TopicMis     (metadata:insert &s6 &e-ab (quote ((evidence (Evidence ((Report r1 (edge b c) (Given a) (STV 1/2 1/2)))))))))
   (UnknownKey   (metadata:set-occ-channel &s6 (OccId 1) mood (Mood happy)))
   (DupKey       (metadata:insert &s6 &e-bc (quote ((cost (Cost 1)) (cost (Cost 2))))))
   (EmptyOrig    (metadata:normalize-channel origin (Origins ())))
   (BadScope     (metadata:normalize-channel permissions (Perm (admin))))
   (RetractMiss  (metadata:retract-occ &s6 (OccId 99)))
   (DriftCaught  &drift6)
   (UnresAtom    (metadata:insert &s6 (quote (edge a (Unresolved target))) ()))
   (UnresChan    (metadata:normalize-channel cost (Unresolved price)))
   (OpenVars
     (let $r (metadata:insert &s6 $ov1 ()) (Pair (get-metatype $ov1) (car-atom $r)))
     (let $r (metadata:atom-channel &s6 &e-ab $ov2) (Pair (get-metatype $ov2) (car-atom $r)))
     (let $r (metadata:merge-channel cost (Cost 1) $ov3) (Pair (get-metatype $ov3) (car-atom $r)))
     (let $r (metadata:authorized-read &gate5 $ov4 &r-nc cost) (Pair (get-metatype $ov4) (car-atom $r)))))
