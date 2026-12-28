; History-sensitive concern for indirectly affected people through a finite
; declared dependency web, integrated with Relay care sessions.
; Completeness and authority hold strictly within the declared web, states,
; histories, changes and objections.

!(import! &self care)

; ============================================================================
; 1. Shared-resource web with diamond paths, a cycle, and an isolated branch
; ============================================================================
; pump-main feeds north-channel and south-pipe; both feed greenhouse (Bea: 2
; paths, 2 reason chains), north-channel feeds workshop (Cy), south-pipe feeds
; quiet-yard (Ari), greenhouse loops back to pump-main (cycle), and east-well
; feeds clinic (Dan: unaffected until a new link connects north-channel).
!(bind! &web (quote (
   (Link pump-main north-channel pressure)
   (Link pump-main south-pipe flow)
   (Link north-channel greenhouse irrigation)
   (Link south-pipe greenhouse backup-water)
   (Link north-channel workshop cooling)
   (Link south-pipe quiet-yard acoustic-hum)
   (Link greenhouse pump-main return-valve)
   (Link east-well clinic sterilizer)
   (Relies Bea greenhouse harvest)
   (Relies Cy workshop craft-cooling)
   (Relies Ari quiet-yard stillness)
   (Relies Dan clinic care-access))))

!(bind! &states (quote (
   (At Ari north quiet (rest explore) (noise cold))
   (At Bea south together (reflect talk) (loneliness))
   (At Cy west craft (mend garden) (dryness))
   (At Dan east care (treat rest) (shortage)))))

; Ari has adjacent pain (Pain Pain Joy -> Signal True True 2);
; Bea has non-adjacent repeated pain (Pain Joy Pain -> Signal False True 2);
; same pain count (2), different temporal order, no global welfare scalar.
!(bind! &histories (quote (
   (History Ari (Pain Pain Joy))
   (History Bea (Pain Joy Pain))
   (History Cy (Joy Neutral))
   (History Dan (Neutral)))))

!(bind! &changes-ok (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk visit) (loneliness)))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west craft (mend garden) ())))))

; Alternative valid plan preserving every person's incomparable value while
; expanding different acceptable menus (no scalar ranking between valid plans).
!(bind! &changes-alt (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore listen) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) ()))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west craft (mend garden sketch) (dryness))))))

!(bind! &plan-ok  (PlanInput tune-pump (quote (pump-main)) &web &states &histories &changes-ok ()))
!(bind! &plan-alt (PlanInput soft-tune (quote (pump-main)) &web &states &histories &changes-alt ()))

!(DerivationSection
   (SingleTarget (care:derive-affected &web (quote (pump-main))))
   (TwoTargets   (care:derive-affected &web (quote (pump-main south-pipe)))))

; ============================================================================
; 2. Pure review, full input transparency, incomparable values & zero authority
; ============================================================================
!(bind! &rev-ok  (care:review &plan-ok))
!(bind! &rev-alt (care:review &plan-alt))
!(bind! &dk-rev  (let (Recommended $d) &rev-ok $d))

!(ReviewAndNoAuthoritySection
   (ReviewTag (car-atom &rev-ok))
   (AltReviewTag (car-atom &rev-alt))
   (DocketHeads (map-atom (cdr-atom &dk-rev) $field (car-atom $field)))
   (DerivedSummary (index-atom &dk-rev 8))
   (PolicyExposed  (index-atom &dk-rev 9))
   (ReviewNoSession (care:session-of &rev-ok) (care:docket-of &rev-ok))
   (ReviewNoCommit  (care:note-dependency-change &rev-ok &web)
                    (care:raise-objection &rev-ok Cy noise)))

; ============================================================================
; 3. Neighboring invalid plans & history-order separation
; ============================================================================
; Value overwrite: improves Ari & Bea while overwriting Cy's value craft -> rush.
!(bind! &ch-value-harm (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) ()))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west rush (mend garden) ())))))

; Omitted indirectly affected person (Cy left out of changes).
!(bind! &ch-omit-cy (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) ())))))

; Adjacent pain unrelieved: Ari only Preserved while Cy Improved.
!(bind! &ch-ari-preserved (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (noise cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) (loneliness)))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west craft (mend garden) ())))))

; Same pain count (2) for Ari, but non-adjacent (Pain Joy Pain) -> Recommended!
!(bind! &hist-nonadj (quote (
   (History Ari (Pain Joy Pain))
   (History Bea (Pain Joy Pain))
   (History Cy (Joy Neutral))
   (History Dan (Neutral)))))

; Continuity broken (Cy Gone), shrunk choices (Ari loses explore), new problem (Bea flood).
!(bind! &ch-lost-subj (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) (loneliness)))
   (Change (At Cy west craft (mend garden) (dryness)) Gone))))

!(bind! &ch-lost-choice (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) (loneliness)))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west craft (mend garden) ())))))

!(bind! &ch-new-prob (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) (loneliness flood)))
   (Change (At Cy west craft (mend garden) (dryness))
           (At Cy west craft (mend garden) ())))))

!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &ari-k $k) (bind! &ari-a $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &bea-k $k) (bind! &bea-a $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &cy-k $k)  (bind! &cy-a $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &dan-k $k) (bind! &dan-a $a)))

!(NeighboringInvalidSection
   (ValueHarm      (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-value-harm ())))
   (OmitCy         (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-omit-cy ())))
   (AdjPainRefused (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-ari-preserved ())))
   (NonAdjAllowed  (car-atom (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &hist-nonadj &ch-ari-preserved ()))))
   (LostSubject    (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-lost-subj ())))
   (LostChoice     (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-lost-choice ())))
   (NewProblem     (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-new-prob ())))
   (ActiveObj      (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &changes-ok (quote ((Objection Cy acoustic-drift))))))
   (MissingMember  (care:open-affected &plan-ok ((To Ari &ari-a) (To Bea &bea-a))))
   (DupAddress     (care:open-affected &plan-ok ((To Ari &ari-a) (To Bea &ari-a) (To Cy &cy-a)))))

; ============================================================================
; 4. Valid consent, single invitation per multi-path person, preview vs commit
; ============================================================================
!(bind! &members3 ((To Ari &ari-a) (To Bea &bea-a) (To Cy &cy-a)))
!(bind! &cs-ok (care:open-affected &plan-ok &members3))
!(bind! &s-ok  (care:session-of &cs-ok))
!(bind! &dk-ok (care:docket-of &cs-ok))
!(bind! &d-ok  (care:delegate-of &s-ok))
!(bind! &dk-alt (let (Recommended $d) &rev-alt $d))

!(bind! &pre-offer (care:inspect-offer &d-ok))
!(bind! &wrong-key (care:reply &ari-k (care:invite &s-ok Bea) Yes &dk-ok))
!(bind! &tampered  (care:reply &bea-k (care:invite &s-ok Bea) Yes &dk-alt))
!(bind! &v-ari     (care:reply &ari-k (care:invite &s-ok Ari) Yes &dk-ok))
!(bind! &v-bea     (care:reply &bea-k (care:invite &s-ok Bea) Yes &dk-ok))
!(bind! &mid-offer (care:inspect-offer &d-ok))
!(bind! &v-cy      (care:reply &cy-k  (care:invite &s-ok Cy)  Yes &dk-ok))
!(bind! &sel-ok    (propose &d-ok))
!(bind! &sim-ok    (preview &sel-ok))
!(bind! &act-ok    (index-atom &sim-ok 3))
!(bind! &early     (care:explain-act &cs-ok &act-ok))
!(bind! &before-st (care:state-of &s-ok))
!(bind! &com-ok    (commit &d-ok &sel-ok))
!(bind! &rep-ok    (commit &d-ok &sel-ok))
!(bind! &after-st  (care:state-of &s-ok))
!(bind! &hist-before (let (Session $w $g $c) &s-ok (world:history $w)))
!(bind! &why       (care:explain-act &cs-ok &act-ok))
!(bind! &wrong-ids (let (Acted $act $sid $digest $ids) &act-ok
                      (care:explain-act &cs-ok (Acted $act $sid $digest (Consented (Ari Bea))))))
!(bind! &hist-after (let (Session $w $g $c) &s-ok (world:history $w)))
!(bind! &late-obj  (care:raise-objection &cs-ok Cy too-late))

!(ValidConsentSection
   (BeforeConsent &pre-offer)
   (WrongKey &wrong-key)
   (TamperedDocket &tampered)
   (Votes &v-ari &v-bea &v-cy)
   (PartialConsent &mid-offer)
   (SimulationMatchesCommit (== &sim-ok (let (Committed $out) &com-ok $out)))
   (SimulationLeftWaiting (care:member (quote (Waiting)) &before-st))
   (AfterCommitClearedWaiting (not (care:member (quote (Waiting)) &after-st)))
   (CommitMatchesAfter (== &after-st (let (Committed $out) &com-ok $out)))
   (ConsentOnAct (index-atom &act-ok 4))
   (PreviewExplanation &early)
   (ExplanationMatches (== &why (Explanation &act-ok &dk-ok)))
   (WrongParticipants &wrong-ids)
   (ReadOnly (== &hist-before &hist-after))
   (ReplaySpent &rep-ok)
   (PostCommitObjNoOp (let (ObjectionRecorded $rc $rv) &late-obj $rc)))

; ============================================================================
; 5. Post-selection changes: dependency edit, objection, withdrawal & re-open
; ============================================================================
; 5a. Dependency change after selection -> stale, then revised 4-person session.
!(bind! &cs-dep (care:open-affected &plan-ok &members3))
!(bind! &s-dep  (care:session-of &cs-dep))
!(bind! &dk-dep (care:docket-of &cs-dep))
!(bind! &d-dep  (care:delegate-of &s-dep))
!(bind! &dep-v1 (care:reply &ari-k (care:invite &s-dep Ari) Yes &dk-dep))
!(bind! &dep-v2 (care:reply &bea-k (care:invite &s-dep Bea) Yes &dk-dep))
!(bind! &dep-v3 (care:reply &cy-k  (care:invite &s-dep Cy)  Yes &dk-dep))
!(bind! &sel-dep (propose &d-dep))
!(bind! &web-ext (union-atom &web (quote ((Link north-channel clinic sterilizer)))))
!(bind! &dep-evt (care:note-dependency-change &cs-dep &web-ext))
!(bind! &com-dep-stale (commit &d-dep &sel-dep))
!(bind! &prop-dep-after (propose &d-dep))
!(bind! &dep-still-waiting (care:member (quote (Waiting)) (care:state-of &s-dep)))

; Revised 4-person plan addressing newly affected Dan commits cleanly.
!(bind! &changes-4 (union-atom &changes-ok (quote (
   (Change (At Dan east care (treat rest) (shortage))
           (At Dan east care (treat rest) ()))))))
!(bind! &plan-4 (PlanInput tune-pump (quote (pump-main)) &web-ext &states &histories &changes-4 ()))
!(bind! &cs-4 (care:open-affected &plan-4 ((To Ari &ari-a) (To Bea &bea-a) (To Cy &cy-a) (To Dan &dan-a))))
!(bind! &s-4  (care:session-of &cs-4))
!(bind! &dk-4 (care:docket-of &cs-4))
!(bind! &d-4  (care:delegate-of &s-4))
!(bind! &r4-v1 (care:reply &ari-k (care:invite &s-4 Ari) Yes &dk-4))
!(bind! &r4-v2 (care:reply &bea-k (care:invite &s-4 Bea) Yes &dk-4))
!(bind! &r4-v3 (care:reply &cy-k  (care:invite &s-4 Cy)  Yes &dk-4))
!(bind! &r4-v4 (care:reply &dan-k (care:invite &s-4 Dan) Yes &dk-4))
!(bind! &com-4 (care:issue &d-4))

; 5b. Objection raised after selection -> stale.
!(bind! &cs-obj (care:open-affected &plan-ok &members3))
!(bind! &s-obj  (care:session-of &cs-obj))
!(bind! &dk-obj (care:docket-of &cs-obj))
!(bind! &d-obj  (care:delegate-of &s-obj))
!(bind! &obj-v1 (care:reply &ari-k (care:invite &s-obj Ari) Yes &dk-obj))
!(bind! &obj-v2 (care:reply &bea-k (care:invite &s-obj Bea) Yes &dk-obj))
!(bind! &obj-v3 (care:reply &cy-k  (care:invite &s-obj Cy)  Yes &dk-obj))
!(bind! &sel-obj (propose &d-obj))
!(bind! &obj-evt (care:raise-objection &cs-obj Cy vibration-risk))
!(bind! &com-obj-stale (commit &d-obj &sel-obj))
!(bind! &prop-obj-after (propose &d-obj))

; 5c. Participant withdrawal via existing care:reply after selection -> stale.
!(bind! &cs-wd (care:open-affected &plan-ok &members3))
!(bind! &s-wd  (care:session-of &cs-wd))
!(bind! &dk-wd (care:docket-of &cs-wd))
!(bind! &d-wd  (care:delegate-of &s-wd))
!(bind! &wd-v1 (care:reply &ari-k (care:invite &s-wd Ari) Yes &dk-wd))
!(bind! &wd-v2 (care:reply &bea-k (care:invite &s-wd Bea) Yes &dk-wd))
!(bind! &wd-v3 (care:reply &cy-k  (care:invite &s-wd Cy)  Yes &dk-wd))
!(bind! &sel-wd (propose &d-wd))
!(bind! &wd-evt (care:reply &bea-k (care:invite &s-wd Bea) Withdraw &dk-wd))
!(bind! &com-wd-stale (commit &d-wd &sel-wd))
!(bind! &prop-wd-after (propose &d-wd))

!(PostSelectionSection
   (DepChangeEvent (let (DependencyChanged $rc $rv) &dep-evt (Pair (car-atom $rc) $rv)))
   (DepStale &com-dep-stale &prop-dep-after &dep-still-waiting)
   (Revised4Commit (car-atom &com-4) (size-atom (let (Committed $xs) &com-4 $xs)))
   (RevisedConsent (let (Committed $xs) &com-4 (index-atom (index-atom $xs 4) 4)))
   (OtherSession (care:explain-act &cs-dep &act-ok))
   (ObjChangeEvent (let (ObjectionRecorded $rc $rv) &obj-evt (Pair (car-atom $rc) $rv)))
   (ObjStale &com-obj-stale &prop-obj-after)
   (WithdrawEvent &wd-evt)
   (WithdrawStale &com-wd-stale &prop-wd-after))

; ============================================================================
; 6. Unresolved data stays open & open caller variables never mutate
; ============================================================================
!(bind! &states-no-cy (quote (
   (At Ari north quiet (rest explore) (noise cold))
   (At Bea south together (reflect talk) (loneliness))
   (At Dan east care (treat rest) (shortage)))))
!(bind! &hist-no-cy (quote (
   (History Ari (Pain Pain Joy))
   (History Bea (Pain Joy Pain))
   (History Dan (Neutral)))))
!(bind! &hist-bad-ev (quote (
   (History Ari (Pain Pain Joy))
   (History Bea (Pain Joy Pain))
   (History Cy (Pain Mystery))
   (History Dan (Neutral)))))
!(bind! &web-unres (union-atom &web (quote ((Unresolved aquifer-link)))))
!(bind! &ch-unres (quote (
   (Change (At Ari north quiet (rest explore) (noise cold))
           (At Ari north quiet (rest explore) (cold)))
   (Change (At Bea south together (reflect talk) (loneliness))
           (At Bea south together (reflect talk) (loneliness)))
   (Change (At Cy west craft (mend garden) (dryness)) (Unresolved cy-outcome)))))

!(UnresolvedSection
   (MissingState    (care:review (PlanInput tune-pump (quote (pump-main)) &web &states-no-cy &histories &changes-ok ())))
   (MissingHistory  (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &hist-no-cy &changes-ok ())))
   (UnknownEvent    (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &hist-bad-ev &changes-ok ())))
   (UnresolvedEdge  (care:review (PlanInput tune-pump (quote (pump-main)) &web-unres &states &histories &changes-ok ())))
   (UnresolvedAfter (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &ch-unres ())))
   (UnknownObjector (care:review (PlanInput tune-pump (quote (pump-main)) &web &states &histories &changes-ok (quote ((Objection Eve unmodeled))))))
   (OpenVarNonMut
     (let $r (care:derive-affected $ov1 (quote (pump-main))) (Pair (get-metatype $ov1) (car-atom $r)))
     (let $r (care:review $ov2) (Pair (get-metatype $ov2) (car-atom $r)))
     (let $r (care:open-affected &plan-ok ((To Ari &ari-a) (To Bea &bea-a) $ov3)) (Pair (get-metatype $ov3) (car-atom $r)))
     (let $r (care:note-dependency-change &cs-ok $ov4) (Pair (get-metatype $ov4) (car-atom $r)))
     (let $r (care:raise-objection &cs-ok Cy $ov5) (Pair (get-metatype $ov5) (car-atom $r)))
     (let $r (care:session-of $ov6) (Pair (get-metatype $ov6) $r))
     (let $r (care:docket-of $ov7) (Pair (get-metatype $ov7) $r))))
