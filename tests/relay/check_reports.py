"""An independently specified publication lifecycle following a live experiment."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_adaptive import LEFT, RIGHT, ROWS, entry, nat, table


DEMO = Path(__file__).resolve().parents[2] / "examples/relay/report.metta"


def opening():
    # An inline job has no parent file to supply the import directory.
    return DEMO.read_text().split("; A local referee")[0].replace(
        '"diagnosis.metta"', '"examples/relay/diagnosis.metta"')


def reports(r):
    prefix = opening()
    approved = lambda who: f"(Committed ((Agree {who})))"
    pre = ["()"]*10 + ["(Result (succ zero))"] + ["()"]*9 + [
        approved("central"), approved("west"), "no-match"]
    # Recompute the public reference from the actual source bytes.
    raw = r.execute(prefix + """
        !(let $d &edition (source:write atoms (quote (Source (Record $d)))))
    """)
    encoded, = json.loads(raw.stdout.splitlines()[-1])
    key = sha256(encoded.encode()).hexdigest()
    notice = f'(Published "{key}" (succ zero))'
    preview = f"({notice})"
    receipt = f"(Committed {preview})"
    full = subprocess.run([r.binary, "--lang", "relay", str(DEMO)], check=True,
                          capture_output=True, text=True, timeout=30)
    expected = [*pre, approved("Referee"), "()", preview, "(Committed ((Decline west)))",
                "stale", "no-match", "()", "()", "no-match", approved("central"),
                approved("west"), approved("Referee"), "()", receipt, "spent"]
    if full.stdout.splitlines() != [f"[{x}]" for x in expected]:
        raise AssertionError((expected, full.stdout))
    r.count += len(expected)

    # Unavailable or mislabeled services confer no vote. That holds even
    # after contributors agree, and does not prevent subsequent withdrawal.
    r.check(prefix + """
        !(report:referee host:relay-kernel "kernel" &judge-key &ref &m &paper &basis)
        !(report:referee host:relay-kernel "kernel" &west-key &bob &m &paper &basis)
        !(care:reply &west-key &ref Yes &edition)
        !(care:reply &judge-key &ref Yes &paper)
        !(world:grant (let (Session $w $g $c) &panel $w) (quote (Rule (take (Invited Referee)) (Agree Referee))))
        !(propose &issue)
        !(care:reply &judge-key &ref No &edition)
        !(care:reply &judge-key &ref Yes &edition)
        !(propose &issue)
    """, *pre, "(NoVote Unavailable)", "NotReferee", "unauthorized", "unauthorized",
            "sealed", "no-match", "(Committed ((Decline Referee)))", "NoOpportunity", "no-match")
    selected = prefix + """
        !(care:reply &judge-key &ref Yes &edition)
        !(bind! &selected (propose &issue))
        !(preview &selected)
    """
    live = [*pre, approved("Referee"), "()", preview]
    r.check(selected + """
        !(add-atom &self (News published))
        !(commit &issue &selected)
        !(commit &issue &selected)
        !(care:state-of &panel)
        !(care:reply &west-key &bob Withdraw &edition)
        !(propose &issue)
    """, *live, "()", receipt, "spent", preview, "NoOpportunity", "no-match")
    for keyname, card, actor in (("central", "alice", "central"), ("judge", "ref", "Referee")):
        r.check(selected + f"""
            !(care:reply &{keyname}-key &{card} Withdraw &edition)
            !(commit &issue &selected)
            !(propose &issue)
        """, *live, f"(Committed ((Decline {actor})))", "stale", "no-match")

    edit = """
        !(remove-atom &self (quote (: editorial (Definition (Pi s Finding Vote) (fn s pass)))))
        !(add-atom &self (quote (: editorial (Definition (Pi s Finding Vote) (fn s veto)))))
    """
    restore = """
        !(remove-atom &self (quote (: editorial (Definition (Pi s Finding Vote) (fn s veto)))))
        !(add-atom &self (quote (: editorial (Definition (Pi s Finding Vote) (fn s pass)))))
    """
    r.check(selected + edit + """
        !(commit &issue &selected)
        !(report:panel &m &paper &basis &members)
        !(report:prepare (math:freeze) &paper &basis)
    """ + restore + """
        !(commit &issue &selected)
        !(bind! &again (report:panel &m &paper &basis &members))
        !(bind! &new (care:delegate-of &again))
        !(commit &new &selected)
        !(care:reply &west-key &bob Withdraw &edition)
        !(propose &new)
        !(care:reply &central-key (care:invite &again central) Yes &edition)
        !(care:reply &west-key (care:invite &again west) Yes &edition)
        !(propose &new)
        !(care:reply &judge-key (care:invite &again Referee) Yes &edition)
        !(commit &new (propose &new))
    """, *live, "()", "()", "changed-theory", "DifferentSignature", "(Blocked 2)",
            "()", "()", "changed-theory", "()", "()", "unauthorized",
            "(Committed ((Decline west)))", "no-match", approved("central"), approved("west"),
            "no-match", approved("Referee"), receipt)

    r.check(prefix + """
!(report:prepare &m &paper (quote (CandidateProof (Refl zero))))
!(let (StudyReport $rs $p $n $f $es $gs) &paper
   (report:prepare &m (quote (StudyReport $rs $p 1 $f $es $gs)) &basis))
!(let (StudyReport $rs $p $n $f $es $gs) &paper
   (report:prepare &m (quote (StudyReport $rs $p 1 $f $es $gs)) Derive))
!(let (StudyReport $rs $p $n $f $es $gs) &paper
   (report:prepare &m (quote (StudyReport $rs $p $n (fn l (fn r direction::Right)) $es $gs)) &basis))
    """, *pre, "(NotCertified type-mismatch)", "(NotCertified type-mismatch)",
            "NoCoverageWitness", f"(NotReplayed (DifferentChoice 1 {LEFT} {RIGHT}))")
    r.check("""!(import! &self lists (nil))
!(import-as! &self mathematics math)
!(import! &self policy (Vote))
!(import! &self adaptive)
!(import! &self readiness (preferReady))
!(import! &self diagnose)
!(import! &self diagnose (bright ReadingBit))
!(import! &self report)
!(import! &self report (Finding))
!(bind! &m (math:freeze))
!(bind! &rows (quote ((0))))
!(bind! &p (diagnose:program (quote (Probe 0 (Identified 0) (Identified 0)))))
!(bind! &rank (quote (Ref preferReady Nat (fn i (ReadingBit i)) Nat)))
!(bind! &es (quote ((Observed (Consult 0 () dialogue zero) central (bright zero) (ReadingBit zero) (bright zero)))))
!(bind! &paper (let* (($r &rows) ($p &p) ($events &es) ($f &rank))
        (quote (StudyReport $r $p 1 $f $events (nil (Pi s Finding Vote))))))
!(adaptive:audit &m &p &es &rank)
!(case (diagnose:verify &m &rows &p 1) (((Verified $claims) Covered) ($bad $bad)))
!(report:prepare &m &paper Derive)""",
            *["()"]*15, "(Replayed zero)", "Covered", "(NotPredicted zero)")

    r.check(prefix + """
!(report:panel &m &paper &basis ((To central &central) (To west &west)))
!(report:panel &m &paper &basis ((To central &central) (To west &west) (To Referee &west)))
!(report:panel &m &paper &basis ((To central &central) (To central &west) (To Referee &judge)))
!(let (StudyReport $rs $p $n $f $es $gs) &paper
 (let $t (map-atom $es $e (case $e (((Observed $site $who $raw $type $v)
       (quote (Observed $site Referee $raw $type $v))) ($choice $choice))))
   (report:panel &m (quote (StudyReport $rs $p $n $f $t $gs)) &basis &members)))
        !(let (StudyReport $rs $p $n $f $es $gs) &paper
          (let* (($rec (map-atom $es $e
                          (case $e (((Observed $site $who $raw $type $v)
                             (quote (Observed $site central $raw $type $v))) ($choice $choice)))))
                 ($changed (quote (StudyReport $rs $p $n $f $rec $gs)))
                 ((Reviewed $edition $proof) (report:prepare &m $changed &basis)))
            (care:reply &judge-key &ref Yes $edition)))
        !(propose &issue)
    """, *pre, "InvalidRoster", "InvalidRoster", "InvalidRoster", "InvalidContributor",
            "unauthorized", "no-match")

    # The second sensor may disagree with every model. Both possible
    # responses have the right type and lead to the same reported index.
    matrix = table(["00", "11"])
    sample = f"""!(import! &self direction (Left))
!(import! &self lists (nil))
!(import-as! &self mathematics math)
!(import! &self policy (Vote))
!(import! &self diagnose)
!(import! &self diagnose (bright dark ReadingBit))
!(import! &self report)
!(import! &self report (Finding))
        !(bind! &m (math:freeze))
        !(bind! &rows (quote {matrix}))
        !(bind! &p (diagnose:program (quote
            (Probe 0 (Probe 1 (Identified 0) (Identified 0))
                     (Probe 1 (Identified 1) (Identified 1))))))
        !(bind! &proof (report:derive &m &rows &p 2))
        (= (submit $es $method)
          (let* (($r &rows) ($p &p)
                 ($paper (quote (StudyReport $r $p 2 (fn l (fn r Left)) $es (nil (Pi s Finding Vote))))))
            (case (report:prepare &m $paper $method)
              (((Reviewed (Edition $s $x $v) $claim) (Accepted $v)) ($bad $bad)))))
    """
    want = ["()"]*12
    for a in range(2):
        for b in range(2):
            events = f"({entry(0, 0, a, 'north')} {entry(1, 1, b, 'north')})"
            for proof in ["Derive", "&proof"]:
                sample += f"!(submit (quote {events}) {proof})\n"
                want.append(f"(Accepted {nat(a)})" if a == b else f"(NotPredicted {nat(a)})")
    r.check(sample, *want)

    # A checked name shares the mathematical justification only.
    # An unvisited row has changed while the actual path is identical.
    swapped = table([ROWS[0], ROWS[1], ROWS[3], ROWS[2]])
    r.check(prefix + f"""
        !(import! &self report (Certification))
        !(let* (((CandidateProof $e) &basis)
                ($xs (report:catalog &rows)) ($p &source))
           (add-atom &self (quote (: covered (Opaque (Certification $xs $p (succ (succ zero))) $e)))))
        !(bind! &edition2 (math:freeze))
        !(bind! &cite (quote (CandidateProof (Ref covered))))
        !(case (report:prepare &edition2 &paper &cite)
           (((Reviewed (Edition $s $x $v) $claim) (Accepted $v)) ($bad $bad)))
        !(let (StudyReport $rs $p $n $f $es $gs) &paper
           (report:prepare &edition2 (quote (StudyReport {swapped} $p $n $f $es $gs)) &cite))
        !(let (StudyReport $rs $p $n $f $es $gs) &paper
           (report:prepare &edition2 (quote (StudyReport {swapped} $p $n $f $es $gs)) Derive))
        !(propose &issue)
    """, *pre, *["()"]*4, "(Accepted (succ zero))", "(NotCertified type-mismatch)",
            "NoCoverageWitness", "changed-theory")
