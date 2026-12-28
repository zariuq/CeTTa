"""Verify examples/relay/reopening_reasons.metta by exhaustive 3x64-subset CeTTa+Python enumeration and controls."""
import argparse
from itertools import combinations
from pathlib import Path
from transport_support import ROOT, S, check, measure_cmd, parse_row, parse_sexprs, run

EXAMPLE = ROOT / "examples/relay/reopening_reasons.metta"

ALL_DEFS = frozenset({"a1", "a2", "b1", "b2", "f", "g"})
ALL_SUBSETS = [
    frozenset(combo)
    for r in range(len(ALL_DEFS) + 1)
    for combo in combinations(sorted(ALL_DEFS), r)
]
DISALLOWED_SYMS = frozenset({
    "add-atom", "remove-atom", "add-reduct", "add-atoms",
    "remove-all-atoms", "change-state!", "new-state",
})
PROTECTED_PREFIXES = (
    "interface:", "math:", "module:", "type:", "theory:", "scope:",
    "principle:", "reasons:", "judgment:", "eqs:", "tel:", "pattern:", "induction:",
)
PROTECTED_BUILTINS = frozenset({
    "take", "search", "amb", "bind!", "import!", "import-as!",
    "map-atom", "filter-atom", "case", "let", "let*", "==",
})
FORBIDDEN_SUMMARY_SYMS = frozenset({"if", "bind!", "Via", "Kept", "Unresolved", "Uses", "Rejected"})

EXP_CLAIM_SRC = (
    "(Has (Pair (Refl (Ref f (Ref a1))) (Refl (Ref g (Ref b1)))) "
    "(Sigma p (Id Nat (Ref f (Ref a1)) (Ref f (Ref a2))) "
    "(Id Nat (Ref g (Ref b1)) (Ref g (Ref b2)))))"
)
EXP_CLAIM, = parse_sexprs(EXP_CLAIM_SRC)


def example_parts():
    marker = "; --- SUMMARY ---"
    text = EXAMPLE.read_text()
    check(marker in text, f"missing marker {marker!r} in {EXAMPLE}")
    return text.split(marker, 1)


def walk_symbols(expr):
    if isinstance(expr, S):
        yield expr.text
    elif isinstance(expr, tuple):
        for part in expr:
            yield from walk_symbols(part)


def peano_to_int(expr):
    n = 0
    cur = expr
    while isinstance(cur, tuple) and len(cur) == 2 and cur[0] == S("succ"):
        n += 1
        cur = cur[1]
    check(cur == S("zero"), f"expected Peano Nat, got {expr!r}")
    return n


def enumerate_frontier(f_const, a_eq, g_const, b_eq):
    """Independently enumerate all 2^6 = 64 subsets for minimal reasons, minimal hitting sets, and sat map."""
    sat_sets = set()
    unsat_exclusions = set()
    sat_by_omit = {}
    for omit in ALL_SUBSETS:
        avail = ALL_DEFS - omit
        block1 = (f_const and "f" in avail) or (a_eq and {"a1", "a2"} <= avail)
        block2 = (g_const and "g" in avail) or (b_eq and {"b1", "b2"} <= avail)
        ok = block1 and block2
        sat_by_omit[omit] = ok
        if ok:
            sat_sets.add(avail)
        else:
            unsat_exclusions.add(omit)

    def minimal_antichain(family):
        return frozenset(x for x in family if not any(y < x for y in family))

    return minimal_antichain(sat_sets), minimal_antichain(unsat_exclusions), sat_by_omit


def check_hygiene(forms, section):
    for sym in walk_symbols(tuple(forms)):
        check(sym not in DISALLOWED_SYMS, f"disallowed mutation symbol {sym!r} in {section}")
    for tok in forms:
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            head = lhs[0] if isinstance(lhs, tuple) and lhs else lhs
            if isinstance(head, S):
                check(not head.text.startswith(PROTECTED_PREFIXES), f"{section} shadows stdlib {head.text!r}")
                check(head.text not in PROTECTED_BUILTINS, f"{section} shadows builtin {head.text!r}")


def verify_surface():
    header_text, summary_text = example_parts()
    header_forms = parse_sexprs(header_text, source=f"{EXAMPLE}:header")
    summary_forms = parse_sexprs(summary_text, source=f"{EXAMPLE}:summary")
    check_hygiene(header_forms, "header")
    check_hygiene(summary_forms, "summary")

    binds = {}
    eqs = {}
    for i, tok in enumerate(header_forms):
        if isinstance(tok, tuple) and len(tok) == 3 and tok[0] == S("="):
            lhs = tok[1]
            if isinstance(lhs, tuple) and lhs and isinstance(lhs[0], S):
                eqs[lhs[0].text] = tok[2]
        if tok == S("!") and i + 1 < len(header_forms):
            form = header_forms[i + 1]
            if isinstance(form, tuple) and len(form) == 3 and form[0] == S("bind!") and isinstance(form[1], S):
                check(form[1].text not in binds, f"duplicate bind! {form[1].text}")
                binds[form[1].text] = form[2]
    req = {"&v1", "&v2", "&v3", "&claim"}
    check(req <= set(binds), f"missing required bindings: {sorted(req - set(binds))}")

    # Validate &claim AST and independent two-block structure.
    check(binds["&claim"] == (S("quote"), EXP_CLAIM), f"&claim AST mismatch: {binds['&claim']!r}")
    sigma = EXP_CLAIM[2]
    binder, blk1, blk2 = sigma[1].text, sigma[2], sigma[3]
    blk1_refs = {s for s in walk_symbols(blk1) if s in ALL_DEFS}
    blk2_refs = {s for s in walk_symbols(blk2) if s in ALL_DEFS}
    check(binder not in set(walk_symbols(blk2)), "Block 2 must not depend on Block 1 binder")
    check(blk1_refs == {"f", "a1", "a2"} and blk2_refs == {"g", "b1", "b2"} and not (blk1_refs & blk2_refs),
          f"blocks must be disjoint: {blk1_refs} vs {blk2_refs}")

    # Ensure replayed-in genuinely invokes interface:replay.
    check("replayed-in" in eqs and "interface:replay" in set(walk_symbols(eqs["replayed-in"])),
          "replayed-in helper must invoke interface:replay")

    summary_syms = set(walk_symbols(tuple(summary_forms)))
    for sym in ("reasons:search", "reasons:carry", "take", "replayed-in", "module:query",
                "type:uses", "Without", "carry-status", "show-row", "&v1", "&v2", "&v3", "&claim"):
        check(sym in summary_syms, f"summary missing real call/binding {sym!r}")
    for bad in FORBIDDEN_SUMMARY_SYMS:
        check(bad not in summary_syms, f"disallowed symbol {bad!r} in summary")


def parse_frontier_rows(rows):
    """Split emitted (Via ...) and (Unresolved (Without ...) (Residual body-check)) rows into sets."""
    reasons = []
    unresolved = []
    for row in rows:
        check(isinstance(row, tuple) and len(row) >= 2 and isinstance(row[0], S), f"bad frontier row: {row!r}")
        if row[0] == S("Via"):
            check(len(row) == 2 and isinstance(row[1], tuple) and all(isinstance(s, S) for s in row[1]),
                  f"bad Via row: {row!r}")
            names = [s.text for s in row[1]]
            check(len(names) == len(set(names)), f"duplicate names in Via: {names}")
            reasons.append(frozenset(names))
        elif row[0] == S("Unresolved"):
            check(len(row) == 3 and isinstance(row[1], tuple) and len(row[1]) == 2
                  and row[1][0] == S("Without") and isinstance(row[1][1], tuple)
                  and all(isinstance(s, S) for s in row[1][1])
                  and row[2] == (S("Residual"), S("body-check")), f"bad Unresolved row: {row!r}")
            names = [s.text for s in row[1][1]]
            check(len(names) == len(set(names)), f"duplicate names in Without: {names}")
            unresolved.append(frozenset(names))
        else:
            raise AssertionError(f"unexpected frontier row tag: {row!r}")
    check(len(reasons) == len(set(reasons)), f"duplicate Reason emitted: {reasons}")
    check(len(unresolved) == len(set(unresolved)), f"duplicate Unresolved emitted: {unresolved}")
    return frozenset(reasons), frozenset(unresolved)


def assert_matches_enumeration(label, rows, f_const, a_eq, g_const, b_eq):
    """Assert exact match for BOTH minimal reasons and minimal unresolved hitting sets (zero subsumed rows)."""
    got_reasons, got_unresolved = parse_frontier_rows(rows)
    exp_reasons, exp_min_unresolved, _ = enumerate_frontier(f_const, a_eq, g_const, b_eq)
    check(got_reasons == exp_reasons, f"{label} reasons mismatch: got={got_reasons} exp={exp_reasons}")
    check(got_unresolved == exp_min_unresolved,
          f"{label} exact minimal unresolved mismatch: got={got_unresolved} exp={exp_min_unresolved}")
    return got_reasons, got_unresolved


def verify_example(binary):
    rows = [parse_row(r) for r in run(binary, EXAMPLE)]
    check(len(rows) == 2 and rows[0][0] == S("ReopeningReasons") and len(rows[0]) == 6,
          f"unexpected summary output: {rows!r}")
    _, v1, v2, v3, without_f, carry = rows[0]

    def inspect(view, *flags):
        tag, (known, reasons), (gap, questions), end = view
        check((tag, known, gap, end) == tuple(map(S, ["Frontier", "Known", "Unresolved", "Done"])), view)
        exp, unresolved, _ = enumerate_frontier(*flags)
        check(unpack(reasons) == exp and unpack(questions) == unresolved, view)
        return exp

    def unpack(xs):
        result = {frozenset(x.text for x in group) for group in xs}
        check(len(result) == len(xs), xs)
        return result

    label, first, kept, lost, reopened, middle, saved, dropped, last = rows[1]
    check(label == S("Saved"), label)
    prior = inspect(first, True, False, True, True)
    all_reasons = inspect(middle, True, True, True, True)
    final = inspect(last, False, True, True, True)
    check(kept[0] == S("Kept") and unpack(kept[1]) == prior and lost == (S("Lost"), ()), rows[1])
    check(reopened[1] == (S("Known"), kept[1]) and reopened[2] == (S("Unresolved"), ())
          and reopened[3] == (S("Next"), (S("Without"), (S("f"),))), reopened)
    check(saved[0] == S("Kept") and unpack(saved[1]) == final == all_reasons - prior, rows[1])
    check(unpack(dropped) == prior, rows[1])

    # V1: incremental take 1 (more) + rest (complete).
    check(v1[0] == S("V1") and v1[1][0] == S("First") and v1[1][1] == S("more")
          and v1[2][0] == S("Rest") and v1[2][1] == S("complete"), f"bad V1 pagination: {v1!r}")
    v1_rows = (v1[1][2],) + v1[2][2]
    v1_reasons, v1_unres = assert_matches_enumeration("V1", v1_rows, True, False, True, True)
    check(frozenset({"f"}) in v1_unres, f"(Without (f)) must be Unresolved in V1: {v1_unres}")

    # V2: incremental take 1 (more) + take 1 (more) + rest (complete).
    check(v2[0] == S("V2") and v2[1][0] == S("First") and v2[1][1] == S("more")
          and v2[2][0] == S("Second") and v2[2][1] == S("more")
          and v2[3][0] == S("Rest") and v2[3][1] == S("complete"), f"bad V2 pagination: {v2!r}")
    v2_rows = (v2[1][2], v2[2][2]) + v2[3][2]
    v2_reasons, v2_unres = assert_matches_enumeration("V2", v2_rows, True, True, True, True)
    check(frozenset({"f"}) not in v2_unres, "(Without (f)) must reopen in V2")
    check(v1_reasons < v2_reasons and len(v2_reasons - v1_reasons) == 2,
          f"V2 must strictly expand V1 reasons by 2: {v1_reasons} -> {v2_reasons}")

    # V3: incremental take 1 (more) + rest (complete).
    check(v3[0] == S("V3") and v3[1][0] == S("First") and v3[1][1] == S("more")
          and v3[2][0] == S("Rest") and v3[2][1] == S("complete"), f"bad V3 pagination: {v3!r}")
    v3_rows = (v3[1][2],) + v3[2][2]
    v3_reasons, _ = assert_matches_enumeration("V3", v3_rows, False, True, True, True)
    check(v3_reasons == v2_reasons - v1_reasons,
          f"V3 must keep exactly the reopened reasons: v3={v3_reasons} vs {v2_reasons - v1_reasons}")

    # Direct (Without (f)) reopening witness.
    check(without_f[0] == S("WithoutF")
          and without_f[1] == (S("InV1"), (S("Residual"), S("body-check")))
          and without_f[2][0] == S("InV2") and without_f[2][1][0] == S("Uses")
          and frozenset(s.text for s in without_f[2][1][1]) == frozenset({"g", "a1", "a2"}),
          f"unexpected WithoutF: {without_f!r}")

    # Carry summary.
    c_map = {e[0].text: e[1:] for e in carry[1:]}
    check(c_map["OldV1ToV2"][0][0] == S("Kept")
          and frozenset(s.text for s in c_map["OldV1ToV2"][0][1]) == frozenset({"f", "g"})
          and c_map["OldV1ToV2"][1] == (S("Replayed"), S("True")), f"bad OldV1ToV2: {c_map['OldV1ToV2']!r}")
    check(c_map["OldV1ToV3"] == ((S("Rejected"), S("source")),), f"bad OldV1ToV3: {c_map['OldV1ToV3']!r}")
    check(c_map["OldV2ToV3"] == ((S("Rejected"), S("source")),), f"bad OldV2ToV3: {c_map['OldV2ToV3']!r}")
    check(c_map["ReopenedV2ToV3"][0][0] == S("Kept")
          and frozenset(s.text for s in c_map["ReopenedV2ToV3"][0][1]) == frozenset({"g", "a1", "a2"})
          and c_map["ReopenedV2ToV3"][1] == (S("Replayed"), S("True")),
          f"bad ReopenedV2ToV3: {c_map['ReopenedV2ToV3']!r}")


def verify_executable_oracle(binary):
    """Independently verify definitions, declarations, all 3x64 subsets in CeTTa, carries, and tamper controls."""
    subsets_metta = "(" + " ".join("(" + " ".join(sorted(s)) + ")" for s in ALL_SUBSETS) + ")"
    probe = example_parts()[0] + f"""
!(import-as! &self mathematics math)

(= (_o-norm $m $t)
   (let (Judged $_k $_g (Normal Nat $v)) (math:review $m (quote (type:normal $t))) $v))

(= (_o-eq-fn $m $name $rhs)
   (let (Judged $_k $_g $r) (math:review $m (quote (type:equal (Pi x Nat Nat) (Ref $name) $rhs)))
     (if (== (get-metatype $r) Expression) (car-atom $r) $r)))

(= (_o-decl-names $m)
   (let (Answers ($ds)) (module:query $m (quote (type:declarations)))
     (map-atom (cdr-atom $ds) (: $name $_ty) $name)))

(= (_o-row $row)
   (case $row
     (((Reason $ns $_p) (Via $ns))
      ((Unresolved $u $why) (Unresolved $u $why))
      ($o $o))))

(= (_o-carry-tag $res)
   (case $res
     (((Reason $ns $_p) (Kept $ns))
      ((Rejected $why) (Rejected $why))
      ($o (if (== (get-metatype $o) Expression) (car-atom $o) $o)))))

(= (_o-sig (Reason $_n (Translation $sig $_s $_src $_dst $_art))) $sig)
(= (_o-art (Reason $_n (Translation $_sig $_s $_src $_dst $art))) $art)

(= (_o-carry-detail $src-m $dst-m $dst-sig $r)
   (let $res (reasons:carry $src-m $dst-m &claim $r 500000)
     (case $res
       (((Reason $ns $pkt)
          (Kept $ns
            (== $pkt (interface:replay $dst-m &claim $pkt 500000))
            (== (_o-sig $res) $dst-sig)
            (== (_o-art $r) (_o-art $res))))
        ($other (_o-carry-tag $other))))))

(= (_o-uses $m $omit)
   (let* (((Has $ct $cT) &claim)
          ((Answers ($ans)) (module:query $m (quote (type:uses $ct $cT (Without $omit))))))
     (case $ans (((Residual $why $_q) (Residual $why)) ($o $o)))))

!(let* (((Signature $sig1) (math:stamp &v1))
        ((Signature $sig2) (math:stamp &v2))
        ((Signature $sig3) (math:stamp &v3))
        ($p1 (take (reasons:search &v1 &claim 500000) 30))
        ($p2 (take (reasons:search &v2 &claim 500000) 30))
        ($p3 (take (reasons:search &v3 &claim 500000) 30))
        ((Page $rows1 $st1) $p1)
        ((Page $rows2 $st2) $p2)
        ((Page $rows3 $st3) $p3)
        ($inc1 (reasons:search &v1 &claim 500000))
        ((Page ($i1a) $ist1a) (take $inc1 1))
        ((Page $i1rest $ist1b) (take $inc1 30))
        ($i1done (take $inc1 1))
        ($inc2 (reasons:search &v2 &claim 500000))
        ((Page ($i2a) $ist2a) (take $inc2 1))
        ($carry-mid (reasons:carry &v2 &v3 &claim $i2a 500000))
        ((Page ($i2b) $ist2b) (take $inc2 1))
        ($carry-mid2 (reasons:carry &v2 &v3 &claim $i2b 500000))
        ((Page $i2rest $ist2c) (take $inc2 30))
        ($i2done (take $inc2 1))
        ($inc3 (reasons:search &v3 &claim 500000))
        ((Page ($i3a) $ist3a) (take $inc3 1))
        ((Page $i3rest $ist3b) (take $inc3 30))
        ($i3done (take $inc3 1))
        ($reasons1 (filter-atom $rows1 $r (== (car-atom $r) Reason)))
        ($reasons2 (filter-atom $rows2 $r (== (car-atom $r) Reason)))
        ($unres1   (filter-atom $rows1 $r (== (car-atom $r) Unresolved)))
        ($c1-to-2 (map-atom $reasons1 $r (_o-carry-detail &v1 &v2 $sig2 $r)))
        ($c1-to-3 (map-atom $reasons1 $r (_o-carry-tag (reasons:carry &v1 &v3 &claim $r 500000))))
        ($c2-to-3 (map-atom $reasons2 $r (_o-carry-detail &v2 &v3 $sig3 $r)))
        ($c2-to-1 (map-atom $reasons2 $r (_o-carry-detail &v2 &v1 $sig1 $r)))
        ($rt-v121 (map-atom $reasons1 $r
          (== $r (reasons:carry &v2 &v1 &claim (reasons:carry &v1 &v2 &claim $r 500000) 500000))))
        ((Reason $n1 $pkt1) (car-atom $reasons1))
        ($cross-replay (interface:replay &v2 &claim $pkt1 500000))
        ($bad-label    (reasons:carry &v1 &v2 &claim (quote (Reason () $pkt1)) 500000))
        ($carry-unres  (reasons:carry &v1 &v2 &claim (car-atom $unres1) 500000))
        ($zero-budget  (take (reasons:search &v2 &claim 0) 5))
        ((Reason $na (Translation $ka $sa $srca $dsta $arta)) $i2a)
        ((Reason $nb (Translation $kb $sb $srcb $dstb $artb)) $i2b)
        ($swap-rep-a   (interface:replay &v2 &claim (quote (Translation $ka $sa $srca $dsta $artb)) 500000))
        ($swap-rep-b   (interface:replay &v2 &claim (quote (Translation $kb $sb $srcb $dstb $arta)) 500000))
        ($swap-carry   (reasons:carry &v2 &v3 &claim (quote (Reason $nb (Translation $kb $sb $srcb $dstb $arta))) 500000))
        ($tr-reopen-v1 (car-atom (interface:translate-one &v1 &claim (Using (g a1 a2)) 500000)))
        ($tr-reopen-v2 (interface:translate-one &v2 &claim (Using (g a1 a2)) 500000))
        ($tr-reopen-v3 (interface:translate-one &v3 &claim (Using (g a1 a2)) 500000))
        ($v-unsat (module:install (quote (Source
          (Record (: a1 (Definition Nat zero)))
          (Record (: a2 (Definition Nat (succ zero))))
          (Record (: f  (Definition (Pi x Nat Nat) (fn x x))))
          (Record (: b1 (Definition Nat zero)))
          (Record (: b2 (Definition Nat zero)))
          (Record (: g  (Definition (Pi x Nat Nat) (fn x zero))))))))
        ($p-unsat (take (reasons:search $v-unsat &claim 500000) 5))
        ($c-unsat (_o-carry-tag (reasons:carry &v1 $v-unsat &claim (car-atom $reasons1) 500000)))
        ($all-omits (quote {subsets_metta}))
        ($enum1 (map-atom $all-omits $o (_o-uses &v1 $o)))
        ($enum2 (map-atom $all-omits $o (_o-uses &v2 $o)))
        ($enum3 (map-atom $all-omits $o (_o-uses &v3 $o))))
   (Oracle
     (ClaimMatches (== &claim (quote {EXP_CLAIM_SRC})))
     (DistinctSigs (and (not (== $sig1 $sig2)) (and (not (== $sig1 $sig3)) (not (== $sig2 $sig3)))))
     (Decls (_o-decl-names &v1) (_o-decl-names &v2) (_o-decl-names &v3))
     (Defs
       (V1 (_o-norm &v1 (quote (Ref a1))) (_o-norm &v1 (quote (Ref a2)))
           (_o-norm &v1 (quote (Ref b1))) (_o-norm &v1 (quote (Ref b2)))
           (_o-eq-fn &v1 f (quote (fn x zero))) (_o-eq-fn &v1 g (quote (fn x zero))))
       (V2 (_o-norm &v2 (quote (Ref a1))) (_o-norm &v2 (quote (Ref a2)))
           (_o-norm &v2 (quote (Ref b1))) (_o-norm &v2 (quote (Ref b2)))
           (_o-eq-fn &v2 f (quote (fn x zero))) (_o-eq-fn &v2 g (quote (fn x zero))))
       (V3 (_o-norm &v3 (quote (Ref a1))) (_o-norm &v3 (quote (Ref a2)))
           (_o-norm &v3 (quote (Ref b1))) (_o-norm &v3 (quote (Ref b2)))
           (_o-eq-fn &v3 f (quote (fn x x)))    (_o-eq-fn &v3 g (quote (fn x zero)))))
     (OneShot
       (V1 $st1 (map-atom $rows1 $r (_o-row $r)))
       (V2 $st2 (map-atom $rows2 $r (_o-row $r)))
       (V3 $st3 (map-atom $rows3 $r (_o-row $r))))
     (Incremental
       (V1 $ist1a $ist1b (== (cons-atom $i1a $i1rest) $rows1) $i1done)
       (V2 $ist2a $ist2b $ist2c (== (cons-atom $i2a (cons-atom $i2b $i2rest)) $rows2) $i2done
           (_o-carry-tag $carry-mid) (_o-carry-tag $carry-mid2))
       (V3 $ist3a $ist3b (== (cons-atom $i3a $i3rest) $rows3) $i3done))
     (CarryMatrix
       (V1ToV2 $c1-to-2)
       (V1ToV3 $c1-to-3)
       (V2ToV3 $c2-to-3)
       (V2ToV1 $c2-to-1)
       (RoundTripV121 $rt-v121))
     (HelperNegatives
       (replayed-in &v2 (quote (Rejected source)))
       (replayed-in &v2 (car-atom $reasons1))
       (carry-status (quote (Rejected source))))
     (ReopenedTranslate
       $tr-reopen-v1
       (car-atom $tr-reopen-v2) (== $tr-reopen-v2 (interface:replay &v2 &claim $tr-reopen-v2 500000))
       (car-atom $tr-reopen-v3) (== $tr-reopen-v3 (interface:replay &v3 &claim $tr-reopen-v3 500000)))
     (TamperAndUnsat $cross-replay $bad-label $carry-unres $zero-budget
                     $swap-rep-a $swap-rep-b $swap-carry $p-unsat $c-unsat)
     (Enum64 $enum1 $enum2 $enum3)))
"""
    rows = [parse_row(r) for r in run(binary, probe)]
    check(len(rows) == 1 and rows[0][0] == S("Oracle"), f"unexpected Oracle output: {rows!r}")
    data = {kv[0].text: kv[1:] for kv in rows[0][1:]}

    # 1. Claim identity, pairwise distinct module stamps, exact declaration sets, and exact definitions.
    check(data["ClaimMatches"] == (S("True"),), "&claim runtime value mismatch")
    check(data["DistinctSigs"] == (S("True"),), "&v1, &v2, &v3 must have pairwise distinct signatures")
    exp_decl_names = (S("Nat"), S("a1"), S("a2"), S("f"), S("b1"), S("b2"), S("g"))
    check(data["Decls"] == (exp_decl_names,) * 3, f"unexpected module declarations: {data['Decls']!r}")
    defs = {
        r[0].text: (peano_to_int(r[1]), peano_to_int(r[2]), peano_to_int(r[3]), peano_to_int(r[4]), r[5], r[6])
        for r in data["Defs"]
    }
    check(defs == {
        "V1": (0, 1, 0, 0, S("Equal"), S("Equal")),
        "V2": (0, 0, 0, 0, S("Equal"), S("Equal")),
        "V3": (0, 0, 0, 0, S("Equal"), S("Equal")),
    }, f"installed definitions mismatch: {defs!r}")

    # 2. Direct one-shot search against 64-subset enumeration (exact minimal reasons + exact minimal hitting sets).
    specs = (("V1", (True, False, True, True)),
             ("V2", (True, True, True, True)),
             ("V3", (False, True, True, True)))
    os_map = {r[0].text: (r[1], r[2]) for r in data["OneShot"]}
    for key, spec in specs:
        status, frows = os_map[key]
        check(status == S("complete"), f"OneShot {key} did not complete: {status!r}")
        assert_matches_enumeration(f"OneShot-{key}", frows, *spec)

    # 3. Exhaustive 3 x 64 = 192 type:uses enumeration directly in CeTTa matching Python's 64-subset lattice.
    for (key, spec), cetta_64 in zip(specs, data["Enum64"]):
        _, _, sat_by_omit = enumerate_frontier(*spec)
        check(len(cetta_64) == 64, f"Enum64 {key} expected 64 results, got {len(cetta_64)}")
        for omit, ans in zip(ALL_SUBSETS, cetta_64):
            if sat_by_omit[omit]:
                check(isinstance(ans, tuple) and len(ans) == 2 and ans[0] == S("Uses")
                      and all(isinstance(s, S) for s in ans[1]),
                      f"Enum64 {key} omit={sorted(omit)} expected Uses, got {ans!r}")
                used = frozenset(s.text for s in ans[1])
                check(used <= ALL_DEFS - omit,
                      f"Enum64 {key} omit={sorted(omit)} used forbidden def: {used} vs {ALL_DEFS - omit}")
            else:
                check(ans == (S("Residual"), S("body-check")),
                      f"Enum64 {key} omit={sorted(omit)} expected (Residual body-check), got {ans!r}")

    # 4. Incremental take 1 -> continue -> post-complete (Page () complete) across all 3 versions + mid-search carry.
    done_page = (S("Page"), (), S("complete"))
    inc = {r[0].text: r[1:] for r in data["Incremental"]}
    check(inc["V1"] == (S("more"), S("complete"), S("True"), done_page), f"bad Incremental V1: {inc['V1']!r}")
    check(inc["V3"] == (S("more"), S("complete"), S("True"), done_page), f"bad Incremental V3: {inc['V3']!r}")
    check(inc["V2"][:5] == (S("more"), S("more"), S("complete"), S("True"), done_page),
          f"bad Incremental V2 pagination: {inc['V2'][:5]!r}")
    check(inc["V2"][5] == (S("Rejected"), S("source")) and inc["V2"][6][0] == S("Kept")
          and frozenset(s.text for s in inc["V2"][6][1]) == frozenset({"g", "a1", "a2"}),
          f"bad mid-search carry: {inc['V2'][5:]!r}")

    # 5. Full carry matrix with replay, target-stamp rewrite, bit-for-bit proof preservation, and V1->V2->V1 round-trip.
    cm = {r[0].text: r[1] for r in data["CarryMatrix"]}
    def check_kept(entries, expected_sets, expected_rej):
        kept = set()
        rej = 0
        for e in entries:
            if isinstance(e, tuple) and e[0] == S("Kept"):
                check(e[2:] == (S("True"), S("True"), S("True")), f"carry replay/stamp/article failed: {e!r}")
                kept.add(frozenset(s.text for s in e[1]))
            elif e == (S("Rejected"), S("source")):
                rej += 1
            else:
                raise AssertionError(f"unexpected carry entry: {e!r}")
        check(kept == expected_sets and rej == expected_rej,
              f"carry matrix mismatch: kept={kept} rej={rej} exp=({expected_sets}, {expected_rej})")

    check_kept(cm["V1ToV2"], {frozenset({"f", "g"}), frozenset({"f", "b1", "b2"})}, 0)
    check(cm["V1ToV3"] == ((S("Rejected"), S("source")), (S("Rejected"), S("source"))),
          f"V1ToV3 must kill both old proofs: {cm['V1ToV3']!r}")
    check_kept(cm["V2ToV3"], {frozenset({"g", "a1", "a2"}), frozenset({"a1", "a2", "b1", "b2"})}, 2)
    check_kept(cm["V2ToV1"], {frozenset({"f", "g"}), frozenset({"f", "b1", "b2"})}, 2)
    check(cm["RoundTripV121"] == (S("True"), S("True")), f"V1->V2->V1 round-trip failed: {cm['RoundTripV121']!r}")

    # 6. Helper negative checks and direct translate-one+replay on reopened reason (g a1 a2).
    check(data["HelperNegatives"] == (S("False"), S("False"), (S("Rejected"), S("source"))),
          f"HelperNegatives failed: {data['HelperNegatives']!r}")
    check(data["ReopenedTranslate"] == (S("Pending"), S("Translation"), S("True"), S("Translation"), S("True")),
          f"ReopenedTranslate mismatch: {data['ReopenedTranslate']!r}")

    # 7. Tamper, budget=0, cross-reason article swap, Unresolved->carry, and unsat negative controls.
    cross_rep, bad_lbl, carry_unr, zero_bud, sw_a, sw_b, sw_c, p_unsat, c_unsat = data["TamperAndUnsat"]
    check(cross_rep == S("ChangedSignature"), f"cross-signature replay must fail: {cross_rep!r}")
    check(bad_lbl == (S("Rejected"), S("support")), f"label tamper must return (Rejected support): {bad_lbl!r}")
    check(carry_unr == (S("Outside"), S("reason")), f"carrying Unresolved must return (Outside reason): {carry_unr!r}")
    check(zero_bud == (S("Page"), ((S("Unresolved"), (S("Without"), ()), (S("Pending"), S("budget"))),), S("complete")),
          f"budget=0 mismatch: {zero_bud!r}")
    check((sw_a, sw_b, sw_c) == (
        (S("Rejected"), S("article")),
        (S("Rejected"), S("article")),
        (S("OriginRefused"), (S("Rejected"), S("article"))),
    ), f"cross-reason article swap mismatch: {(sw_a, sw_b, sw_c)!r}")
    check(p_unsat[0] == S("Page") and p_unsat[2] == S("complete") and len(p_unsat[1]) == 1
          and p_unsat[1][0][:2] == (S("Unresolved"), (S("Without"), ())),
          f"unsat module search must produce only Unresolved (Without ()): {p_unsat!r}")
    check(c_unsat == S("SourceRefused"), f"carry into unsat module must be SourceRefused: {c_unsat!r}")


def retained(binary):
    # Hold a prefix before the edit. The preview has its own cursor.
    first, retry, outside = run(binary, example_parts()[0] + """
!(bind! &front (let (Ready $c) (reasons:retain &v1 &claim 500000) $c))
!(bind! &first (let (Yield $row $c) (App &front Next) $c))
!(let* (($records (App &first Evidence))
        ($preview (App &first Remaining))
        ((Page $xs $how) (take $preview 1))
        ($cancel (work:cancel $preview))
        ((Revised $stays $lost $new) (App &first (At &v2 500000)))
        ($evidence (App $new Evidence))
        ((Page $more $end) (take (App $new Remaining) 9)))
   (Paused $stays $lost (map-atom $evidence $row (replayed-in &v2 $row))
           (map-atom $records $row (replayed-in &v2 $row))
           (map-atom $more $x (show-row $x)) $end $how $cancel
           (App &first View) (App &front View)
           (App &first (App &front View)) (App &first (At &v2 -1))))

!(let* (((Revised $kept $lost $low) (App &first (At &v2 0)))
        ((Yield $why $after) (App $low Next))
        ((Revised $none $nothing $again) (App $after (At &v2 500000)))
        ((Yield $reason $tail) (App $again Next)))
   (Retry $kept $lost $why (App $after View) (show-row $reason)))
!(reasons:retain &v1 (quote (Has $t Nat)) 500000)
""")
    tag, kept, lost, replay, stale, more, end, status, cancelled, view, root, bad, budget = parse_row(first)
    check((tag, kept, lost, replay, stale) ==
          (S("Paused"), (S("Kept"), ((S("f"), S("g")),)), (S("Lost"), ()),
           (S("True"),), (S("False"),)), first)
    check((end, status, cancelled) == tuple(map(S, ["complete", "more", "cancelled"])), first)
    assert_matches_enumeration("retained", ((S("Via"), kept[1][0]), *more), True, True, True, True)
    check(view == parse_row("[(Frontier (Known ((f g))) (Unresolved ()) (Next (Without (f))))]"), view)
    check(root == parse_row("[(Frontier (Known ()) (Unresolved ()) (Next (Without ())))]"), root)
    check(bad == (S("Outside"), S("request")) and budget == (S("Outside"), S("budget")), first)
    check(retry == "[(Retry (Kept ()) (Lost ((Drop (f g) (Pending budget)))) "
          "(Unresolved (Without ()) (Pending budget)) (Frontier (Known ()) (Unresolved (())) Done) "
          "(Via (f g)))]" and outside == "[(Outside open)]", (retry, outside))


def run_bench(binary, runs):
    hdr = example_parts()[0]
    ex_lines = run(binary, EXAMPLE)
    base_ins, _, _ = measure_cmd([str(binary), "--quiet", "--lang", "relay", "-e", hdr + "\n!(Ok)\n"], runs, ["[(Ok)]"])
    ex_ins, ex_rss, ex_dt = measure_cmd([str(binary), "--quiet", "--lang", "relay", str(EXAMPLE)], runs, ex_lines)
    text = EXAMPLE.read_text()
    print(f"\n=== REOPENING-REASONS EVALUATION COSTS (median of {runs} runs; header={base_ins/1e6:.2f}M) ===")
    print(f"  reopening_reasons.metta: {len(text.splitlines())} lines ({len(text.encode())} B) | "
          f"{ex_ins/1e6:.2f}M ins (delta {(ex_ins-base_ins)/1e6:+.2f}M) | proc_RSS {ex_rss/1024:.1f} MiB | proc_sec {ex_dt:.3f}s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs >= 1, "--runs must be >= 1")
    binary = args.binary.resolve(strict=True)
    verify_surface()
    verify_example(binary)
    verify_executable_oracle(binary)
    retained(binary)
    print("PASS: reopening_reasons example, 3x64 CeTTa+Python enumeration, incremental search, carry matrix & controls")
    if args.bench:
        run_bench(binary, args.runs)


if __name__ == "__main__":
    main()
