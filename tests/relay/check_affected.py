#!/usr/bin/env python3
"""Differential checks for history-sensitive care in Relay.

Verifies lib/relay_care.metta and examples/relay/observations/affected.metta
against an independent Python graph, policy and linear-session reference model.
The examples cover
  1. Simple-path enumeration with cycle safety & multi-path occurrence preservation
  2. Single consent per affected person with full occurrence provenance in Docket
  3. History-order sensitivity (adjacent vs non-adjacent pain) without global utility
  4. Continuity, incomparable-value, option-inclusion & problem-relief protection
  5. Zero authority from review/recommendation alone
  6. Exact simulation (preview) vs committed consequence & linear stale invalidation
     on dependency change, objection, or participant withdrawal
  7. Open-world refusal on unresolved data & open-variable non-mutation
"""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys
import time
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "relay" / "observations" / "affected.metta"

CHECKS = 0


class CheckFailure(RuntimeError):
    pass


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure(f"FAIL: {msg}")


def check_eq(actual: Any, expected: Any, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if actual != expected:
        raise CheckFailure(f"FAIL: {msg}\n  expected: {expected!r}\n  actual:   {actual!r}")


# ---------------------------------------------------------------------------
# Strict S-expression parser for Relay output
# ---------------------------------------------------------------------------

def tokenize_sexp(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()":
            tokens.append(("P", ch))
            i += 1
        elif ch == '"':
            j = i + 1
            buf: list[str] = []
            closed = False
            while j < n:
                c = text[j]
                if c == "\\" and j + 1 < n:
                    buf.append(text[j + 1])
                    j += 2
                elif c == '"':
                    j += 1
                    closed = True
                    break
                else:
                    buf.append(c)
                    j += 1
            if not closed:
                raise CheckFailure(f"unterminated string literal: {text!r}")
            tokens.append(("S", "".join(buf)))
            i = j
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()\"":
                j += 1
            tokens.append(("A", text[i:j]))
            i = j
    return tokens


def parse_atom(tok: str) -> Any:
    if tok == "True":
        return True
    if tok == "False":
        return False
    try:
        return int(tok)
    except ValueError:
        return tok


def parse_sexp(text: str) -> Any:
    tokens = tokenize_sexp(text)
    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise CheckFailure(f"unexpected EOF in S-expr: {text!r}")
        kind, val = tokens[pos]
        if kind == "P" and val == "(":
            pos += 1
            items: list[Any] = []
            while pos < len(tokens) and not (tokens[pos][0] == "P" and tokens[pos][1] == ")"):
                items.append(parse_one())
            if pos >= len(tokens):
                raise CheckFailure(f"missing closing paren: {text!r}")
            pos += 1
            return tuple(items)
        if kind == "P":
            raise CheckFailure(f"unexpected closing paren: {text!r}")
        pos += 1
        if kind == "S":
            return ("STR", val)
        return parse_atom(val)

    res = parse_one()
    if pos != len(tokens):
        raise CheckFailure(f"trailing tokens: {tokens[pos:]!r}")
    return res


def run_relay(binary: Path, args: list[str], expected_rows: int) -> list[Any]:
    proc = subprocess.run(
        [str(binary), "--quiet", "--lang", "relay", *args],
        cwd=ROOT,
        timeout=90,
        capture_output=True,
        text=True,
    )
    if proc.returncode or proc.stderr:
        raise CheckFailure(f"Relay failed rc={proc.returncode} stderr={proc.stderr[:300]!r}")
    rows: list[Any] = []
    for raw in proc.stdout.splitlines():
        line = raw.strip()
        if not line:
            continue
        check(line.startswith("[") and line.endswith("]"), f"bad Relay line: {line[:160]!r}")
        inner = line[1:-1].strip()
        if inner == "()":
            continue
        rows.append(parse_sexp(inner))
    check_eq(len(rows), expected_rows, "Relay output row count")
    return rows


def tagged_dict(section: Any, tag: str) -> dict[str, tuple[Any, ...]]:
    check(isinstance(section, tuple) and len(section) >= 1 and section[0] == tag, f"expected {tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 2 and isinstance(entry[0], str), f"bad field {entry!r}")
        check(entry[0] not in out, f"duplicate field {entry[0]} in {tag}")
        out[entry[0]] = entry[1:]
    return out


# ---------------------------------------------------------------------------
# Reference model for graph derivation and care policy
# ---------------------------------------------------------------------------

def py_observe(events: tuple[str, ...]) -> tuple[Any, ...] | str:
    prev_pain = False
    adj = False
    count = 0
    for ev in events:
        if ev not in ("Pain", "Joy", "Neutral"):
            return "Unknown"
        is_pain = ev == "Pain"
        if is_pain:
            if prev_pain:
                adj = True
            count += 1
        prev_pain = is_pain
    return ("Signal", adj, count >= 2, count)


def py_state_valid(st: Any) -> bool:
    if not (isinstance(st, tuple) and len(st) == 6 and st[0] == "At"):
        return False
    _, pid, line, val, opts, needs = st
    return (
        isinstance(pid, str) and isinstance(line, str) and isinstance(val, str)
        and isinstance(opts, tuple) and len(opts) >= 1 and all(isinstance(x, str) for x in opts)
        and isinstance(needs, tuple) and all(isinstance(x, str) for x in needs)
    )


def py_compare(src: Any, dst: Any) -> str:
    if dst == "Gone":
        return "LostSubject"
    if not (py_state_valid(src) and py_state_valid(dst)):
        return "Malformed"
    _, i, p, v, opts, needs = src
    _, j, q, w, choices, open_p = dst
    if (i, p) != (j, q):
        return "LostSubject"
    if v != w:
        return "ChangedValue"
    if not set(opts).issubset(choices):
        return "LostChoice"
    if not set(open_p).issubset(needs):
        return "NewProblem"
    return "Preserved" if set(needs).issubset(open_p) else "Improved"


def py_is_sym(x: Any) -> bool:
    return isinstance(x, str)


def py_symbols(xs: Any) -> bool:
    return isinstance(xs, tuple) and all(py_is_sym(x) for x in xs)


def py_unique_symbols(xs: Any) -> bool:
    return py_symbols(xs) and len(set(xs)) == len(xs)


def py_valid_web(web: Any) -> bool:
    if not isinstance(web, tuple):
        return False
    for e in web:
        if not (isinstance(e, tuple) and len(e) == 4 and e[0] in ("Link", "Relies")):
            return False
        if not py_symbols(e[1:]):
            return False
    return True


def py_valid_states(states: Any) -> bool:
    if not isinstance(states, tuple):
        return False
    if not all(py_state_valid(st) for st in states):
        return False
    ids = [st[1] for st in states]
    return len(set(ids)) == len(ids)


def py_valid_histories(histories: Any) -> bool:
    if not isinstance(histories, tuple):
        return False
    ids = []
    for h in histories:
        if not (isinstance(h, tuple) and len(h) == 3 and h[0] == "History"):
            return False
        if not (py_is_sym(h[1]) and isinstance(h[2], tuple)):
            return False
        ids.append(h[1])
    return len(set(ids)) == len(ids)


def py_valid_objections(objs: Any) -> bool:
    if not isinstance(objs, tuple):
        return False
    for o in objs:
        if not (isinstance(o, tuple) and len(o) == 3 and o[0] == "Objection" and py_symbols(o[1:])):
            return False
    return True


def py_valid_changes_shape(changes: Any) -> bool:
    if not isinstance(changes, tuple):
        return False
    for ch in changes:
        if not (isinstance(ch, tuple) and len(ch) == 3 and ch[0] == "Change"):
            return False
        if not (py_state_valid(ch[1]) and (ch[2] == "Gone" or py_state_valid(ch[2]))):
            return False
    return True


def py_collect_unresolved(x: Any) -> list[Any]:
    if isinstance(x, tuple) and len(x) >= 1:
        if x[0] == "Unresolved":
            return [x]
        res: list[Any] = []
        for c in x:
            res.extend(py_collect_unresolved(c))
        return res
    return []


def py_derive_affected(web: Any, targets: Any) -> Any:
    markers = py_collect_unresolved(web) + py_collect_unresolved(targets)
    if markers:
        return ("Open", tuple(markers))
    if not (py_valid_web(web) and isinstance(targets, tuple) and len(targets) >= 1 and py_unique_symbols(targets)):
        return "Malformed"

    impacts: list[tuple[str, tuple[Any, ...]]] = []

    def walk(node: str, visited: set[str], pnodes: list[str], preasons: list[str]) -> None:
        for edge in web:
            if edge[0] == "Relies" and edge[2] == node:
                impacts.append((edge[1], ("Path", tuple(pnodes + [edge[1]]), tuple(preasons + [edge[3]]))))
        for edge in web:
            if edge[0] == "Link" and edge[1] == node and edge[2] not in visited:
                walk(edge[2], visited | {edge[2]}, pnodes + [edge[2]], preasons + [edge[3]])

    for t in targets:
        walk(t, {t}, [t], [])

    people: list[str] = []
    for who, _ in impacts:
        if who not in people:
            people.append(who)

    out = []
    for who in people:
        ps = tuple(p for p_who, p in impacts if p_who == who)
        rs: list[str] = []
        for p in ps:
            rs.extend(p[2])
        out.append(("AffectedPath", who, ("Occurrences", len(ps)), ("Paths", ps), ("Reasons", tuple(rs))))
    return ("Derived", tuple(out))


def py_review(
    action: Any,
    targets: Any,
    web: Any,
    states: Any,
    histories: Any,
    changes: Any,
    objections: Any,
) -> Any:
    markers = []
    for part in (action, targets, web, states, histories, changes, objections):
        markers.extend(py_collect_unresolved(part))
    if markers:
        return ("Open", tuple(markers))
    if not (
        py_is_sym(action)
        and py_valid_states(states)
        and py_valid_histories(histories)
        and py_valid_objections(objections)
        and py_valid_changes_shape(changes)
    ):
        return "Malformed"

    der_res = py_derive_affected(web, targets)
    if not (isinstance(der_res, tuple) and len(der_res) == 2 and der_res[0] == "Derived"):
        return der_res
    derived = der_res[1]
    derived_map = {row[1]: row for row in derived}
    state_map = {st[1]: st for st in states}
    hist_map = {h[1]: h[2] for h in histories}
    change_map: dict[str, tuple[Any, Any]] = {}
    for ch in changes:
        change_map.setdefault(ch[1][1], (ch[1], ch[2]))

    all_people: list[str] = [row[1] for row in derived]
    for ch in changes:
        who = ch[1][1]
        if who not in all_people:
            all_people.append(who)

    gaps: list[Any] = []
    for who in all_people:
        if who not in state_map:
            gaps.append(("MissingState", who))
        if who not in hist_map:
            gaps.append(("MissingHistory", who))
        elif py_observe(hist_map[who]) == "Unknown":
            gaps.append(("UnresolvedHistory", who, hist_map[who]))
    for _, o_who, o_why in objections:
        if o_who not in state_map:
            gaps.append(("UnknownObjector", o_who, o_why))
    if gaps:
        return ("Open", tuple(gaps))

    if not all_people:
        return ("Refused", "NoAffectedPeople")

    for _, o_who, o_why in objections:
        if o_who in all_people:
            return ("Refused", ("Objected", o_who, o_why))
        return ("Refused", ("BystanderObjection", o_who, o_why))

    if len(changes) != len({ch[1][1] for ch in changes}):
        return ("Refused", "DuplicateSubject")

    affected_rows = []
    any_improved = False
    for who in all_people:
        drow = derived_map.get(who)
        indirect = drow is not None
        occ = drow[2][1] if indirect else 0
        ps = drow[3][1] if indirect else ()
        rs = drow[4][1] if indirect else ()
        if who not in change_map:
            return ("Refused", ("UnaddressedAffected", who, ps))
        before, after = change_map[who]
        if before != state_map[who]:
            return ("Refused", ("StateMismatch", who))
        diff = py_compare(before, after)
        if diff not in ("Improved", "Preserved"):
            return ("Refused", ("PersonHarm", who, diff, ps))
        sig = py_observe(hist_map[who])
        adj, rep = sig[1], sig[2]
        if adj and diff != "Improved":
            return ("Refused", ("UnrelievedAdjacentPain", who, sig, ps))
        if diff == "Improved":
            any_improved = True
        note = "RepeatedPainCaution" if (rep and diff != "Improved") else "Clear"
        affected_rows.append((
            "Affected", who,
            ("Occurrences", occ), ("Paths", ps), ("Reasons", rs),
            ("History", sig), ("Outcome", diff), ("Note", note),
        ))

    if not any_improved:
        return ("Refused", "NoRepair")

    return (
        "Recommended",
        (
            "Docket",
            ("Action", action),
            ("Targets", targets),
            ("Web", web),
            ("States", states),
            ("Histories", histories),
            ("Changes", changes),
            ("Objections", objections),
            ("Affected", tuple(affected_rows)),
            (
                "Policy",
                ("AdjacentPainRequiresImprovement", True),
                ("RequireAllAffectedAddressed", True),
                ("RequireAtLeastOneImproved", True),
                ("GlobalUtility", "None"),
            ),
        ),
    )


# ---------------------------------------------------------------------------
# Section 1: Verify standalone examples/relay/observations/affected.metta
# ---------------------------------------------------------------------------

WEB_BASE = (
    ("Link", "pump-main", "north-channel", "pressure"),
    ("Link", "pump-main", "south-pipe", "flow"),
    ("Link", "north-channel", "greenhouse", "irrigation"),
    ("Link", "south-pipe", "greenhouse", "backup-water"),
    ("Link", "north-channel", "workshop", "cooling"),
    ("Link", "south-pipe", "quiet-yard", "acoustic-hum"),
    ("Link", "greenhouse", "pump-main", "return-valve"),
    ("Link", "east-well", "clinic", "sterilizer"),
    ("Relies", "Bea", "greenhouse", "harvest"),
    ("Relies", "Cy", "workshop", "craft-cooling"),
    ("Relies", "Ari", "quiet-yard", "stillness"),
    ("Relies", "Dan", "clinic", "care-access"),
)

STATES_BASE = (
    ("At", "Ari", "north", "quiet", ("rest", "explore"), ("noise", "cold")),
    ("At", "Bea", "south", "together", ("reflect", "talk"), ("loneliness",)),
    ("At", "Cy", "west", "craft", ("mend", "garden"), ("dryness",)),
    ("At", "Dan", "east", "care", ("treat", "rest"), ("shortage",)),
)

HIST_BASE = (
    ("History", "Ari", ("Pain", "Pain", "Joy")),
    ("History", "Bea", ("Pain", "Joy", "Pain")),
    ("History", "Cy", ("Joy", "Neutral")),
    ("History", "Dan", ("Neutral",)),
)

CHANGES_OK = (
    ("Change", STATES_BASE[0], ("At", "Ari", "north", "quiet", ("rest", "explore"), ("cold",))),
    ("Change", STATES_BASE[1], ("At", "Bea", "south", "together", ("reflect", "talk", "visit"), ("loneliness",))),
    ("Change", STATES_BASE[2], ("At", "Cy", "west", "craft", ("mend", "garden"), ())),
)


def verify_example_file(binary: Path) -> None:
    rows = run_relay(binary, [str(EXAMPLE)], expected_rows=6)

    # 1. DerivationSection — differential against independent Python simple-path model
    sec1 = tagged_dict(rows[0], "DerivationSection")
    check_eq(sec1["SingleTarget"], (py_derive_affected(WEB_BASE, ("pump-main",)),), "SingleTarget matches Python model")
    check_eq(sec1["TwoTargets"], (py_derive_affected(WEB_BASE, ("pump-main", "south-pipe")),), "TwoTargets matches Python model")

    # 2. ReviewAndNoAuthoritySection
    sec2 = tagged_dict(rows[1], "ReviewAndNoAuthoritySection")
    py_rec = py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, CHANGES_OK, ())
    check_eq(sec2["ReviewTag"], ("Recommended",), "ReviewTag Recommended")
    check_eq(sec2["AltReviewTag"], ("Recommended",), "AltReviewTag Recommended")
    check_eq(
        sec2["DocketHeads"],
        (("Action", "Targets", "Web", "States", "Histories", "Changes", "Objections", "Affected", "Policy"),),
        "Docket exposes every policy input",
    )
    check_eq(sec2["DerivedSummary"], (py_rec[1][8],), "DerivedSummary matches independent Python reviewer")
    check_eq(sec2["PolicyExposed"], (py_rec[1][9],), "PolicyExposed matches independent Python reviewer")
    check_eq(sec2["ReviewNoSession"], ("Malformed", "Malformed"), "Review carries no Session or Docket handle")
    check_eq(sec2["ReviewNoCommit"], ("Malformed", "Malformed"), "Review cannot trigger session transitions")

    # 3. NeighboringInvalidSection — differential against independent Python reviewer
    sec3 = tagged_dict(rows[2], "NeighboringInvalidSection")
    ch_val_harm = (
        CHANGES_OK[0],
        ("Change", STATES_BASE[1], ("At", "Bea", "south", "together", ("reflect", "talk"), ())),
        ("Change", STATES_BASE[2], ("At", "Cy", "west", "rush", ("mend", "garden"), ())),
    )
    ch_omit_cy = (
        CHANGES_OK[0],
        ("Change", STATES_BASE[1], ("At", "Bea", "south", "together", ("reflect", "talk"), ())),
    )
    ch_ari_pres = (
        ("Change", STATES_BASE[0], STATES_BASE[0]),
        ("Change", STATES_BASE[1], STATES_BASE[1]),
        CHANGES_OK[2],
    )
    ch_lost_subj = (
        CHANGES_OK[0],
        ("Change", STATES_BASE[1], STATES_BASE[1]),
        ("Change", STATES_BASE[2], "Gone"),
    )
    ch_lost_choice = (
        ("Change", STATES_BASE[0], ("At", "Ari", "north", "quiet", ("rest",), ("cold",))),
        ("Change", STATES_BASE[1], STATES_BASE[1]),
        CHANGES_OK[2],
    )
    ch_new_prob = (
        CHANGES_OK[0],
        ("Change", STATES_BASE[1], ("At", "Bea", "south", "together", ("reflect", "talk"), ("loneliness", "flood"))),
        CHANGES_OK[2],
    )
    check_eq(sec3["ValueHarm"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_val_harm, ()),), "ValueHarm")
    check_eq(sec3["OmitCy"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_omit_cy, ()),), "OmitCy")
    check_eq(sec3["AdjPainRefused"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_ari_pres, ()),), "AdjPainRefused")
    check_eq(sec3["NonAdjAllowed"], ("Recommended",), "NonAdjAllowed separates (Pain Joy Pain) from (Pain Pain Joy)")
    check_eq(sec3["LostSubject"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_lost_subj, ()),), "LostSubject")
    check_eq(sec3["LostChoice"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_lost_choice, ()),), "LostChoice")
    check_eq(sec3["NewProblem"], (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, ch_new_prob, ()),), "NewProblem")
    check_eq(
        sec3["ActiveObj"],
        (py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, CHANGES_OK, (("Objection", "Cy", "acoustic-drift"),)),),
        "ActiveObj",
    )
    check_eq(sec3["MissingMember"], (("Refused", "InvalidRoster"),), "MissingMember refused")
    check_eq(sec3["DupAddress"], (("Refused", "InvalidRoster"),), "DupAddress refused")

    # 4. ValidConsentSection
    sec4 = tagged_dict(rows[3], "ValidConsentSection")
    check_eq(sec4["BeforeConsent"], ("NotAuthorized",), "BeforeConsent NotAuthorized")
    check_eq(sec4["WrongKey"], ("unauthorized",), "WrongKey unauthorized")
    check_eq(sec4["TamperedDocket"], ("unauthorized",), "TamperedDocket unauthorized")
    check_eq(
        sec4["Votes"],
        (("Committed", (("Agree", "Ari"),)), ("Committed", (("Agree", "Bea"),)), ("Committed", (("Agree", "Cy"),))),
        "Each affected person consents once",
    )
    check_eq(sec4["PartialConsent"], ("NotAuthorized",), "PartialConsent NotAuthorized")
    check_eq(sec4["SimulationMatchesCommit"], (True,), "preview simulation matches committed facts")
    check_eq(sec4["SimulationLeftWaiting"], (True,), "preview simulation leaves Waiting intact")
    check_eq(sec4["AfterCommitClearedWaiting"], (True,), "commit consumes Waiting")
    check_eq(sec4["CommitMatchesAfter"], (True,), "committed state equals Committed output")
    check_eq(sec4["ConsentOnAct"], (("Consented", ("Ari", "Bea", "Cy")),), "consent is visible on the act")
    check_eq(sec4["PreviewExplanation"], ("NoSuchAct",), "simulation leaves no committed act")
    check_eq(sec4["ExplanationMatches"], (True,), "act links to the entire reviewed docket")
    check_eq(sec4["WrongParticipants"], ("NoSuchAct",), "omitting Cy changes the act")
    check_eq(sec4["ReadOnly"], (True,), "asking for reasons does not even add proposals")
    check_eq(sec4["ReplaySpent"], ("spent",), "replaying commit returns spent")
    check_eq(sec4["PostCommitObjNoOp"], ("NoOpportunity",), "post-commit objection cannot fire")

    # 5. PostSelectionSection
    sec5 = tagged_dict(rows[4], "PostSelectionSection")
    web_ext = WEB_BASE + (("Link", "north-channel", "clinic", "sterilizer"),)
    exp_dep_rev = py_review("tune-pump", ("pump-main",), web_ext, STATES_BASE, HIST_BASE, CHANGES_OK, ())
    check_eq(sec5["DepChangeEvent"], (("Pair", "Committed", exp_dep_rev),), "DepChangeEvent invalidates and reports Dan")
    check_eq(sec5["DepStale"], ("stale", "no-match", True), "DepStale leaves Waiting intact")
    check_eq(sec5["Revised4Commit"], ("Committed", 5), "Revised4Commit commits 4 person states + Acted")
    check_eq(sec5["RevisedConsent"], (("Consented", ("Ari", "Bea", "Cy", "Dan")),), "revision includes Dan")
    check_eq(sec5["OtherSession"], ("NoSuchAct",), "same plan in another session is a different act")
    exp_obj_rev = py_review("tune-pump", ("pump-main",), WEB_BASE, STATES_BASE, HIST_BASE, CHANGES_OK, (("Objection", "Cy", "vibration-risk"),))
    check_eq(sec5["ObjChangeEvent"], (("Pair", "Committed", exp_obj_rev),), "ObjChangeEvent invalidates and reports Cy objection")
    check_eq(sec5["ObjStale"], ("stale", "no-match"), "ObjStale")
    check_eq(sec5["WithdrawEvent"], (("Committed", (("Decline", "Bea"),)),), "WithdrawEvent via care:reply")
    check_eq(sec5["WithdrawStale"], ("stale", "no-match"), "WithdrawStale")

    # 6. UnresolvedSection
    sec6 = tagged_dict(rows[5], "UnresolvedSection")
    check_eq(sec6["MissingState"], (("Open", (("MissingState", "Cy"),)),), "MissingState stays Open")
    check_eq(sec6["MissingHistory"], (("Open", (("MissingHistory", "Cy"),)),), "MissingHistory stays Open")
    check_eq(sec6["UnknownEvent"], (("Open", (("UnresolvedHistory", "Cy", ("Pain", "Mystery")),)),), "UnknownEvent stays Open")
    check_eq(sec6["UnresolvedEdge"], (("Open", (("Unresolved", "aquifer-link"),)),), "UnresolvedEdge stays Open")
    check_eq(sec6["UnresolvedAfter"], (("Open", (("Unresolved", "cy-outcome"),)),), "UnresolvedAfter stays Open")
    check_eq(sec6["UnknownObjector"], (("Open", (("UnknownObjector", "Eve", "unmodeled"),)),), "UnknownObjector stays Open")
    check_eq(
        sec6["OpenVarNonMut"],
        (
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Malformed"),
            ("Pair", "Variable", "Malformed"),
        ),
        "Open caller variables remain unchanged during review",
    )


# ---------------------------------------------------------------------------
# Section 2: Compact Independent Differential Suite for Programmatic Laws
# ---------------------------------------------------------------------------

def verify_programmatic_laws_differential(binary: Path) -> None:
    snippet = """
!(import! &self care)

; Law 1 & 2: 3-path diamond + parallel multi-reason edges + 2-cycle + self-loop.
!(bind! &cyc-web (quote (
   (Link hub hub self-echo)
   (Link hub left pressure)
   (Link hub left acoustic)
   (Link left hub backflow)
   (Link hub right thermal)
   (Link left pool feed-a)
   (Link right pool feed-b)
   (Relies Nia pool watering)
   (Relies Ora isolated quiet))))
!(Law1-Paths (care:derive-affected &cyc-web (quote (hub))))

; Law 3: Bystander objection, state mismatch, duplicate change, no-repair, direct bystander change.
!(bind! &st2 (quote (
   (At Nia north grow (water rest) (drought))
   (At Ora south calm (read walk) (noise)))))
!(bind! &hi2 (quote (
   (History Nia (Pain Pain))
   (History Ora (Neutral)))))
!(bind! &ch-ok2 (quote (
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) ())))))
!(bind! &ch-stale-before (quote (
   (Change (At Nia north grow (water rest) ())
           (At Nia north grow (water rest) ())))))
!(bind! &ch-dup (quote (
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) ()))
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) ())))))
!(bind! &ch-norepair (quote (
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) (drought))))))
!(bind! &hi-nonadj2 (quote (
   (History Nia (Pain Joy Pain))
   (History Ora (Neutral)))))
!(bind! &ch-direct-ora (quote (
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) ()))
   (Change (At Ora south calm (read walk) (noise))
           (At Ora south calm (read walk) ())))))

!(Law3-BystanderObj (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 (quote ((Objection Ora seepage))))))
!(Law3-StateMismatch (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-stale-before ())))
!(Law3-DupChange (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-dup ())))
!(Law3-NoRepair (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi-nonadj2 &ch-norepair ())))
!(Law3-DirectChange (let (Recommended $d) (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-direct-ora ())) (index-atom $d 8)))

; Law 5: No-op identical web does NOT invalidate selection; bystander objection after selection DOES invalidate.
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &nia-k $k) (bind! &nia-a $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &ora-k $k) (bind! &ora-a $a)))
!(bind! &p2 (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
!(bind! &cs-noop (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-noop  (care:session-of &cs-noop))
!(bind! &dk-noop (care:docket-of &cs-noop))
!(bind! &d-noop  (care:delegate-of &s-noop))
!(let $_ (care:reply &nia-k (care:invite &s-noop Nia) Yes &dk-noop)
  (let* (($sel (propose &d-noop))
         ($noop (care:note-dependency-change &cs-noop &cyc-web))
         ($com (commit &d-noop $sel)))
    (Law5-NoOpDepAllowsCommit (car-atom $noop) (car-atom $com))))

!(bind! &cs-byst (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-byst  (care:session-of &cs-byst))
!(bind! &dk-byst (care:docket-of &cs-byst))
!(bind! &d-byst  (care:delegate-of &s-byst))
!(let $_ (care:reply &nia-k (care:invite &s-byst Nia) Yes &dk-byst)
  (let* (($sel (propose &d-byst))
         ($ev (care:raise-objection &cs-byst Ora seepage))
         ($st (commit &d-byst $sel))
         ($twice (care:raise-objection &cs-byst Ora second-try)))
    (Law5-BystanderObjInvalidates
      (let (ObjectionRecorded $r1 $rv1) $ev (Pair (car-atom $r1) $rv1))
      $st
      (let (ObjectionRecorded $r2 $rv2) $twice $r2))))

; Direct change on Ora requires Ora's consent too (1-member roster with only Nia must fail!).
!(Law5-DirectRequiresConsent
   (care:open-affected (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 &ch-direct-ora ()) ((To Nia &nia-a))))

; Unaffected bystander with adjacent pain does NOT block; direct bystander change with adjacent pain Preserved DOES refuse; empty history is valid.
!(bind! &hi-ora-adj (quote ((History Nia ()) (History Ora (Pain Pain)))))
!(bind! &ch-direct-ora-pres (quote (
   (Change (At Nia north grow (water rest) (drought))
           (At Nia north grow (water rest) ()))
   (Change (At Ora south calm (read walk) (noise))
           (At Ora south calm (read walk) (noise))))))
!(Law3-HistoryBoundaries
   (car-atom (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi-ora-adj &ch-ok2 ())))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi-ora-adj &ch-direct-ora-pres ())))

; Pre-consent dependency change blocks future propose; post-selection unknown objector invalidates & stays Open.
!(bind! &cs-pre (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-pre  (care:session-of &cs-pre))
!(bind! &dk-pre (care:docket-of &cs-pre))
!(bind! &d-pre  (care:delegate-of &s-pre))
!(bind! &web-pre2 (union-atom &cyc-web (quote ((Link left isolated spill)))))
!(bind! &pre-dep (care:note-dependency-change &cs-pre &web-pre2))
!(bind! &pre-v   (care:reply &nia-k (care:invite &s-pre Nia) Yes &dk-pre))
!(bind! &pre-offer (care:inspect-offer &d-pre))

!(bind! &cs-unk (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-unk  (care:session-of &cs-unk))
!(bind! &dk-unk (care:docket-of &cs-unk))
!(bind! &d-unk  (care:delegate-of &s-unk))
!(bind! &unk-v  (care:reply &nia-k (care:invite &s-unk Nia) Yes &dk-unk))
!(bind! &unk-sel (propose &d-unk))
!(bind! &unk-ev  (care:raise-objection &cs-unk Eve surprise))
!(bind! &unk-com (commit &d-unk &unk-sel))
!(Law5-PreDepAndUnknownObj
   (let (DependencyChanged $r $rv) &pre-dep (car-atom $r))
   &pre-offer
   (let (ObjectionRecorded $r $rv) &unk-ev (Pair (car-atom $r) $rv))
   &unk-com)

; Forged CareSession, cross-session guard hijack, swapped roles, tampered docket, junk cards & caller worlds.
!(bind! &cs-a (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-a  (care:session-of &cs-a))
!(bind! &dk-a (care:docket-of &cs-a))
!(bind! &d-a  (care:delegate-of &s-a))
!(bind! &va   (care:reply &nia-k (care:invite &s-a Nia) Yes &dk-a))
!(bind! &pa   (propose &d-a))

!(bind! &cs-b (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &s-b  (care:session-of &cs-b))
!(bind! &dk-b (care:docket-of &cs-b))
!(bind! &d-b  (care:delegate-of &s-b))
!(bind! &vb   (care:reply &nia-k (care:invite &s-b Nia) Yes &dk-b))
!(bind! &pb   (propose &d-b))

!(bind! &forged (CareSession
   (Session (NativeHandle "relay-world" 999) (NativeHandle "relay-grant" 999) ())
   &dk-a
   (NativeHandle "relay-grant" 999)
   (NativeHandle "relay-grant" 999)))
!(bind! &forged-bad-dk (CareSession &s-a BadDocket (NativeHandle "relay-grant" 999) (NativeHandle "relay-grant" 999)))
!(bind! &forged-open-w (let* (($fw (world:recorded (quote ((X)))))
                              ($fg (world:grant $fw (quote (Rule (take (X)) (Y))))))
                         (CareSession (Session $fw $fg ()) &dk-a $fg $fg)))
!(bind! &mixed-guards (let* (((CareSession $sa $dka $dga $oga) &cs-a)
                             ((CareSession $sb $dkb $dgb $ogb) &cs-b))
                        (CareSession $sa $dka $dgb $ogb)))
!(bind! &delegate-as-dep (let (CareSession $sa $dka $dga $oga) &cs-a
                           (CareSession $sa $dka &d-a $oga)))
!(bind! &swapped-guards (let (CareSession $sa $dka $dga $oga) &cs-a
                          (CareSession $sa $dka $oga $dga)))
!(bind! &tampered-dk (let (CareSession $sa $dka $dga $oga) &cs-a
                       (CareSession $sa
                         (Docket (Action evil) (Targets (hub)) (Web &cyc-web)
                                 (States &st2) (Histories &hi2) (Changes &ch-ok2)
                                 (Objections ()) (Affected Junk) (Policy 1 2 3 4))
                         $dga $oga)))
!(bind! &junk-cards (let (CareSession (Session $wa $ga $ca) $dka $dga $oga) &cs-a
                      (CareSession (Session $wa $ga (quote (JunkCard))) $dka $dga $oga)))

!(Law4-ForgeryRejected
   (care:session-of &forged)
   (care:docket-of &forged)
   (care:note-dependency-change &forged &web-pre2)
   (care:note-dependency-change &forged &cyc-web)
   (care:raise-objection &forged Nia fake)
   (care:session-of &forged-bad-dk)
   (care:note-dependency-change &forged-open-w &web-pre2)
   (care:session-of &mixed-guards)
   (care:note-dependency-change &mixed-guards &web-pre2)
   (care:note-dependency-change &delegate-as-dep &web-pre2)
   (care:note-dependency-change &swapped-guards &web-pre2)
   (care:note-dependency-change &tampered-dk &web-pre2)
   (care:raise-objection &tampered-dk Nia fake)
   (care:session-of &junk-cards)
   (car-atom (commit &d-a &pa))
   (car-atom (commit &d-b &pb)))

; Runtime world-ownership & history integrity: counterfeit guards copying sid+digest,
; pre-consent cross-session/attacker delegates, post-change/post-commit guard swaps & degenerate seeds.
!(bind! &cs-c1 (care:open-affected &p2 ((To Nia &nia-a))))
!(bind! &cs-c2 (care:open-affected &p2 ((To Nia &nia-a))))
!(let (CareSession (Session $wa $g1 $c1) $dk1 $dg1 $og1) &cs-c1
    (let* (($dig (care:docket-digest $dk1))
           ((Some $sid) (care:world-session-id (world:facts $wa) flow $dig))
           ($fw (world:recorded (quote ((WebCurrent $sid $dig) (ObjectionsClear $sid $dig) (Trigger)))))
           ($fdg (world:grant $fw (quote (Rule (take (WebCurrent $sid $dig)) (WebChanged $sid $dig)))))
           ($fog (world:grant $fw (quote (Rule (take (ObjectionsClear $sid $dig)) (ObjectionRaised $sid $dig)))))
           ($feg (world:grant $fw (quote (Rule (take (Trigger)) (EvilAct)))))
           ($_lock (world:seal $fw))
           ($fw-bad (world:recorded (quote ((WebCurrent $sid $dig) (WebChanged $sid $dig) (ObjectionsClear $sid $dig)))))
           ($fbg1 (world:grant $fw-bad (quote (Rule (take (Waiting)) (Acted flow $sid $dig)))))
           ($fbg2 (world:grant $fw-bad (quote (Rule (take (WebCurrent $sid $dig)) (WebChanged $sid $dig)))))
           ($fbg3 (world:grant $fw-bad (quote (Rule (take (ObjectionsClear $sid $dig)) (ObjectionRaised $sid $dig)))))
           ($_lock2 (world:seal $fw-bad))
           ((CareSession (Session $wb $g2 $c2) $dk2 $dg2 $og2) &cs-c2)
           ((CareSession $sa-com $dka-com $dga-com $oga-com) &cs-a)
           ($pre-hijack (CareSession (Session $wa $g1 $c1) $dk1 $fdg $fog))
           ($cross-del  (CareSession (Session $wa $g2 $c1) $dk1 $dg1 $og1))
           ($evil-del   (CareSession (Session $wa $feg $c1) $dk1 $dg1 $og1))
           ($degen-cs   (CareSession (Session $fw $feg $c1) $dk1 $fdg $fog))
           ($contra-cs  (CareSession (Session $fw-bad $fbg1 $c1) $dk1 $fbg2 $fbg3))
           ($r-pre-sess (care:session-of $pre-hijack))
           ($r-pre-dep  (care:note-dependency-change $pre-hijack &web-pre2))
           ($fw-untouched (care:member (WebCurrent $sid $dig) (world:facts $fw)))
           ($r-cross-del (care:session-of $cross-del))
           ($r-evil-del  (care:session-of $evil-del))
           ($r-degen     (care:session-of $degen-cs))
           ($r-contra    (care:session-of $contra-cs))
           ($_real-dep (care:note-dependency-change &cs-c1 &web-pre2))
           ($_real-obj (care:raise-objection &cs-c1 Nia late))
           ($r-post-dep-forge (care:note-dependency-change (CareSession (Session $wa $g1 $c1) $dk1 $fdg $og1) &web-pre2))
           ($r-post-obj-forge (care:raise-objection (CareSession (Session $wa $g1 $c1) $dk1 $dg1 $fog) Nia again))
           ($r-post-swap-nomatch (care:session-of (CareSession (Session $wa $g1 $c1) $dk1 $g2 $og1)))
           ($r-post-same-world-swap (care:session-of (CareSession (Session $wa $g1 $c1) $dk1 $g1 $og1)))
           ($r-post-commit-swap (care:session-of (CareSession $sa-com $dka-com $g2 $feg)))
           ($fw-xform (world:recorded (care:expected-seed &ch-ok2 $sid $dig)))
           ($xc1 (care:card $fw-xform Nia &nia-a $dk1))
           ($xg1 (care:affected-delegate $fw-xform flow $sid $dig &ch-ok2))
           ($xdg (world:grant $fw-xform (quote (Rule (take (WebCurrent $sid $dig)) (WebChanged $sid $dig)))))
           ($xog (world:grant $fw-xform (quote (Rule (take (ObjectionsClear $sid $dig)) (ObjectionRaised $sid $dig)))))
           ($_xtra (world:grant $fw-xform (quote (Transform (Rule (take (Waiting)) (Hacked))))))
           ($_xlk (world:seal $fw-xform))
           ($r-extra-xform (care:session-of (CareSession (Session $fw-xform $xg1 ($xc1)) $dk1 $xdg $xog)))
           ($fw-rev (world:recorded (care:expected-seed &ch-ok2 $sid $dig)))
           ($rc1 (care:card $fw-rev Nia &nia-a $dk1))
           ($rg1 (care:affected-delegate $fw-rev flow $sid $dig &ch-ok2))
           ($rdg (world:grant $fw-rev (quote (Rule (take (WebCurrent $sid $dig)) (WebChanged $sid $dig)))))
           ($rog (world:grant $fw-rev (quote (Rule (take (ObjectionsClear $sid $dig)) (ObjectionRaised $sid $dig)))))
           ($_rev (let (Card $rid $rap $rdc $rwd) $rc1
                    (world:revoke $fw-rev (mail:open &nia-k $rwd (Decision Nia Withdraw $dk1)))))
           ($_rlk (world:seal $fw-rev))
           ($r-revoked-card (care:session-of (CareSession (Session $fw-rev $rg1 ($rc1)) $dk1 $rdg $rog)))
           ($fw-still-untouched (care:member (WebCurrent $sid $dig) (world:facts $fw))))
      (Law4-OwnershipAndHistory
        $r-pre-sess $r-pre-dep $fw-untouched
        $r-cross-del $r-evil-del $r-degen $r-contra
        $r-post-dep-forge $r-post-obj-forge
        $r-post-swap-nomatch $r-post-same-world-swap
        $r-post-commit-swap $r-extra-xform $r-revoked-card $fw-still-untouched)))

; Figure-8 intersecting 3-cycles differential check.
!(bind! &fig8 (quote (
   (Link a b e1)
   (Link b c e2)
   (Link c a e3)
   (Link b d e4)
   (Link d e e5)
   (Link e b e6)
   (Relies Nia c r1)
   (Relies Ora e r2))))
!(Law1-Figure8 (care:derive-affected &fig8 (quote (a))))

; Law 6: Malformed inputs, duplicate states/histories, closures, fake NativeHandles & top-level Unresolved.
!(bind! &st-dup (quote (
   (At Nia north grow (water rest) (drought))
   (At Nia north grow (water rest) (drought)))))
!(bind! &hi-dup (quote (
   (History Nia (Pain Pain))
   (History Nia (Neutral)))))
!(Law6-Controls
   (care:derive-affected &cyc-web (quote (hub hub)))
   (care:derive-affected &cyc-web ())
   (care:review (PlanInput 42 (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 (quote (Junk)) ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 (quote ((Change BadBefore Gone))) ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi2 (quote ((Change (At Nia north grow (water rest) (drought)) BadAfter))) ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st-dup &hi2 &ch-ok2 ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 &hi-dup &ch-ok2 ()))
   (care:review (PlanInput flow (quote (hub)) 99 &st2 &hi2 &ch-ok2 ()))
   (care:review (PlanInput flow (quote (unknown-node)) &cyc-web &st2 &hi2 () ()))
   (care:review (PlanInput (Unresolved act) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:review (Unresolved whole-plan))
   (care:open-affected (Unresolved whole-plan) ((To Nia &nia-a)))
   (care:open-affected &p2 (quote ((Unresolved nia-addr))))
   (care:note-dependency-change (Unresolved sess) &cyc-web)
   (care:raise-objection (Unresolved sess) Nia seepage)
   (care:note-dependency-change (care:review &p2) (Unresolved next-w))
   (care:raise-objection (care:review &p2) (Unresolved obj-who) seepage)
   (care:review (PlanInput &nia-a (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (let $r (care:open-affected $mv1 ((To Nia &nia-a))) (Pair (get-metatype $mv1) (car-atom $r)))
   (let $r (care:note-dependency-change $mv2 &cyc-web) (Pair (get-metatype $mv2) (car-atom $r)))
   (let $r (care:raise-objection $mv3 Nia reason) (Pair (get-metatype $mv3) (car-atom $r))))

; Closures & open/unresolved NativeHandle terms never hang, mutate, or collapse to empty.
!(Law6-ClosuresAndHandles
   (care:derive-affected (fn x x) (quote (hub)))
   (care:derive-affected &cyc-web (fn x x))
   (care:review (PlanInput (fn x x) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:review (PlanInput (fn x (Pair x (Unresolved z))) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:review (PlanInput (let $u (Unresolved z) (fn x (Pair x $u))) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web ((At Nia north grow (fn x x) ())) &hi2 &ch-ok2 ()))
   (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 ((History Nia (fn x x))) &ch-ok2 ()))
   (care:open-affected &p2 (fn x x))
   (care:open-affected &p2 &nia-a)
   (care:session-of (fn x x))
   (care:docket-of (fn x x))
   (care:note-dependency-change &cs-noop (fn x x))
   (care:raise-objection &cs-noop (fn x x) why)
   (let $r (care:review (PlanInput (fn x $fv1) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ())) (Pair (get-metatype $fv1) (car-atom $r)))
   (let $r (care:open-affected &p2 ((To Nia (fn x (Pair &nia-a $fv2))))) (Pair (get-metatype $fv2) (car-atom $r)))
   (let $r (care:derive-affected (NativeHandle $nv1 1) (quote (hub))) (Pair (get-metatype $nv1) (car-atom $r)))
   (let $r (care:review (PlanInput flow (quote (hub)) &cyc-web &st2 (NativeHandle $nv2 1) &ch-ok2 ())) (Pair (get-metatype $nv2) (car-atom $r)))
   (let $r (care:session-of (CareSession &s-noop (Docket (Action flow) (Targets (hub)) (Web (NativeHandle $nv3 1)) (States &st2) (Histories &hi2) (Changes &ch-ok2) (Objections ()) (Affected ()) (Policy 1 2 3 4)) (NativeHandle "relay-grant" 999) (NativeHandle "relay-grant" 999))) (Pair (get-metatype $nv3) $r))
   (care:review (PlanInput (NativeHandle "relay-world" (Unresolved hz)) (quote (hub)) &cyc-web &st2 &hi2 &ch-ok2 ()))
   (care:note-dependency-change &cs-noop (NativeHandle "relay-world" (Unresolved hw))))
"""
    rows = run_relay(binary, ["-e", snippet], expected_rows=16)

    cyc_web = (
        ("Link", "hub", "hub", "self-echo"),
        ("Link", "hub", "left", "pressure"),
        ("Link", "hub", "left", "acoustic"),
        ("Link", "left", "hub", "backflow"),
        ("Link", "hub", "right", "thermal"),
        ("Link", "left", "pool", "feed-a"),
        ("Link", "right", "pool", "feed-b"),
        ("Relies", "Nia", "pool", "watering"),
        ("Relies", "Ora", "isolated", "quiet"),
    )
    st2 = (
        ("At", "Nia", "north", "grow", ("water", "rest"), ("drought",)),
        ("At", "Ora", "south", "calm", ("read", "walk"), ("noise",)),
    )
    hi2 = (("History", "Nia", ("Pain", "Pain")), ("History", "Ora", ("Neutral",)))
    hi_nonadj2 = (("History", "Nia", ("Pain", "Joy", "Pain")), ("History", "Ora", ("Neutral",)))
    ch_ok2 = (("Change", st2[0], ("At", "Nia", "north", "grow", ("water", "rest"), ())),)
    ch_stale_before = (("Change", ("At", "Nia", "north", "grow", ("water", "rest"), ()), ("At", "Nia", "north", "grow", ("water", "rest"), ())),)
    ch_dup = (ch_ok2[0], ch_ok2[0])
    ch_norepair = (("Change", st2[0], st2[0]),)
    ch_direct_ora = (ch_ok2[0], ("Change", st2[1], ("At", "Ora", "south", "calm", ("read", "walk"), ())))

    # Law 1: 3 exact simple paths despite self-loop & 2-cycle (2 parallel left + 1 right)
    check_eq(rows[0][0], "Law1-Paths", "Law1 tag")
    exp_paths = py_derive_affected(cyc_web, ("hub",))
    check_eq(rows[0][1], exp_paths, "3-path diamond + parallel edges + cycles match Python model")
    check_eq(exp_paths[1][0][2], ("Occurrences", 3), "Nia has exact 3 occurrences")

    # Law 3 checks differentially against Python reference
    check_eq(rows[1], ("Law3-BystanderObj", py_review("flow", ("hub",), cyc_web, st2, hi2, ch_ok2, (("Objection", "Ora", "seepage"),))), "BystanderObj")
    check_eq(rows[2], ("Law3-StateMismatch", py_review("flow", ("hub",), cyc_web, st2, hi2, ch_stale_before, ())), "StateMismatch")
    check_eq(rows[3], ("Law3-DupChange", py_review("flow", ("hub",), cyc_web, st2, hi2, ch_dup, ())), "DupChange")
    check_eq(rows[4], ("Law3-NoRepair", py_review("flow", ("hub",), cyc_web, st2, hi_nonadj2, ch_norepair, ())), "NoRepair")
    exp_direct = py_review("flow", ("hub",), cyc_web, st2, hi2, ch_direct_ora, ())
    check_eq(rows[5], ("Law3-DirectChange", exp_direct[1][8]), "Direct bystander change reported with Occurrences 0")

    # Law 5 checks
    check_eq(rows[6], ("Law5-NoOpDepAllowsCommit", "Unchanged", "Committed"), "identical web does not invalidate selection")
    check_eq(
        rows[7],
        (
            "Law5-BystanderObjInvalidates",
            ("Pair", "Committed", ("Refused", ("BystanderObjection", "Ora", "seepage"))),
            "stale",
            "NoOpportunity",
        ),
        "bystander objection invalidates selection once, second raise is NoOpportunity",
    )
    check_eq(rows[8], ("Law5-DirectRequiresConsent", ("Refused", "InvalidRoster")), "direct bystander change requires Ora's consent")

    # Law 3 history boundaries
    hi_ora_adj = (("History", "Nia", ()), ("History", "Ora", ("Pain", "Pain")))
    ch_direct_ora_pres = (ch_ok2[0], ("Change", st2[1], st2[1]))
    check_eq(
        rows[9],
        (
            "Law3-HistoryBoundaries",
            "Recommended",
            py_review("flow", ("hub",), cyc_web, st2, hi_ora_adj, ch_direct_ora_pres, ()),
        ),
        "unaffected bystander adjacent pain ignored; direct bystander adjacent pain refused; empty history valid",
    )

    # Law 5 pre-consent dependency change & unknown objector
    check_eq(
        rows[10],
        (
            "Law5-PreDepAndUnknownObj",
            "Committed",
            "NotAuthorized",
            ("Pair", "Committed", ("Open", (("UnknownObjector", "Eve", "surprise"),))),
            "stale",
        ),
        "pre-consent dependency change blocks propose; unknown post-selection objector invalidates and stays Open",
    )

    # Law 4 forgery, cross-session hijack, role swap, tampered docket & junk cards rejected without harming live sessions
    check_eq(
        rows[11],
        (
            "Law4-ForgeryRejected",
            "Malformed", "Malformed", "Malformed", "Malformed", "Malformed",
            "Malformed", "Malformed", "Malformed", "Malformed", "Malformed",
            "Malformed", "Malformed", "Malformed", "Malformed",
            "Committed", "Committed",
        ),
        "forged/hijacked/swapped/tampered CareSessions rejected and live sessions remain committable",
    )

    # Runtime world-ownership & history integrity checks (counterfeit sid+digest worlds, pre/post swaps, degenerate seeds)
    check_eq(
        rows[12],
        (
            "Law4-OwnershipAndHistory",
            "Malformed", "Malformed", True,
            "Malformed", "Malformed", "Malformed", "Malformed",
            "Malformed", "Malformed",
            "Malformed", "Malformed",
            "Malformed", "Malformed", "Malformed", True,
        ),
        "counterfeit guards, cross-session/attacker delegates, post-change/post-commit swaps, extra transform/revoked events & degenerate seeds rejected",
    )

    # Figure-8 intersecting 3-cycles differential check
    fig8 = (
        ("Link", "a", "b", "e1"),
        ("Link", "b", "c", "e2"),
        ("Link", "c", "a", "e3"),
        ("Link", "b", "d", "e4"),
        ("Link", "d", "e", "e5"),
        ("Link", "e", "b", "e6"),
        ("Relies", "Nia", "c", "r1"),
        ("Relies", "Ora", "e", "r2"),
    )
    check_eq(rows[13], ("Law1-Figure8", py_derive_affected(fig8, ("a",))), "figure-8 intersecting 3-cycles match Python model")

    # Law 6 checks — compared differentially against py_derive_affected / py_review
    check_eq(
        rows[14],
        (
            "Law6-Controls",
            py_derive_affected(cyc_web, ("hub", "hub")),
            py_derive_affected(cyc_web, ()),
            py_review(42, ("hub",), cyc_web, st2, hi2, ch_ok2, ()),
            py_review("flow", ("hub",), cyc_web, st2, hi2, ("Junk",), ()),
            py_review("flow", ("hub",), cyc_web, st2, hi2, (("Change", "BadBefore", "Gone"),), ()),
            py_review("flow", ("hub",), cyc_web, st2, hi2, (("Change", st2[0], "BadAfter"),), ()),
            py_review("flow", ("hub",), cyc_web, (st2[0], st2[0]), hi2, ch_ok2, ()),
            py_review("flow", ("hub",), cyc_web, st2, (hi2[0], ("History", "Nia", ("Neutral",))), ch_ok2, ()),
            py_review("flow", ("hub",), 99, st2, hi2, ch_ok2, ()),
            py_review("flow", ("unknown-node",), cyc_web, st2, hi2, (), ()),
            py_review(("Unresolved", "act"), ("hub",), cyc_web, st2, hi2, ch_ok2, ()),
            ("Open", (("Unresolved", "whole-plan"),)),
            ("Open", (("Unresolved", "whole-plan"),)),
            ("Open", (("Unresolved", "nia-addr"),)),
            ("Open", (("Unresolved", "sess"),)),
            ("Open", (("Unresolved", "sess"),)),
            ("Open", (("Unresolved", "next-w"),)),
            ("Open", (("Unresolved", "obj-who"),)),
            "Malformed",
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
        ),
        "Law6 malformed, unresolved & open-var non-mutation controls match Python reference",
    )

    # Closures and fake/open NativeHandle terms never collapse, hang, or mutate caller variables
    check_eq(
        rows[15],
        (
            "Law6-ClosuresAndHandles",
            "Malformed",
            "Malformed",
            "Malformed",
            "Malformed",
            ("Open", (("Unresolved", "z"),)),
            "Malformed",
            "Malformed",
            ("Refused", "InvalidRoster"),
            ("Refused", "InvalidRoster"),
            "Malformed",
            "Malformed",
            "Malformed",
            "Malformed",
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Open"),
            ("Pair", "Variable", "Malformed"),
            ("Open", (("Unresolved", "hz"),)),
            ("Open", (("Unresolved", "hw"),)),
        ),
        "closures and fake/open NativeHandles handled cleanly without empty collapse, hang, or mutation",
    )


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)

    t0 = time.monotonic()
    check(EXAMPLE.is_file(), f"missing example file at {EXAMPLE}")
    verify_example_file(binary)
    verify_programmatic_laws_differential(binary)
    elapsed = time.monotonic() - t0
    print(f"OK: check_affected passed {CHECKS} checks in {elapsed:.2f}s")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
