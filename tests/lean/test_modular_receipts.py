import io
import json
import sqlite3
import tempfile
import unittest
from pathlib import Path

from compare_checkers import observations
from modular_receipts import AxiomDependencies, DeclarationLedger, owned_declarations, string_name
from qualify_batches import check_reference_root, valid_for_export


def theorem_export(offset=0, erased=False, definition="P", proof="p"):
    names = {s: offset + i for i, s in enumerate(("P", "Q", "p", "statement", "h", "p2"), 1)}
    terms = {s: offset + i for i, s in enumerate(("P", "Q", "p", "p2", "statement"), 1)}
    rows = [{"meta": {"format": {"version": "3.1.0"}, "exporter": {"name": "lean4export", "version": "3.1.0"}}}]
    for i in range(offset):
        rows.extend([{"in": i + 1, "str": {"pre": 0, "str": f"unused{i}"}}, {"ie": i, "bvar": i}])
    rows.extend({"in": i, "str": {"pre": 0, "str": s}} for s, i in names.items())
    prop = offset
    rows.append({"ie": prop, "sort": 0})
    for s, index in terms.items():
        rows.append({"ie": index, "const": {"name": names[s], "us": []}})
    for s, ty in (("P", prop), ("Q", prop), ("p", terms["P"]), ("p2", terms["P"])):
        rows.append({"axiom": {"name": names[s], "levelParams": [], "type": ty, "isUnsafe": False}})
    rows.append({"def": {"name": names["statement"], "type": prop, "levelParams": [],
                         "value": terms[definition], "all": [names["statement"]],
                         "hints": {"regular": 0}, "safety": "safe"}})
    interface = {"name": names["h"], "levelParams": [], "type": terms["statement"]}
    if erased:
        rows.append({"axiom": {**interface, "isUnsafe": False}})
    else:
        rows.append({"thm": {**interface, "all": [names["h"]], "value": terms[proof]}})
    return io.StringIO("\n".join(map(json.dumps, rows)))


class ModularReceiptsTest(unittest.TestCase):
    def setUp(self):
        connection = sqlite3.connect(":memory:")
        self.addCleanup(connection.close)
        self.ledger = DeclarationLedger(connection)

    def test_reindexed_earlier_proof(self):
        self.assertEqual(self.ledger.check_batch(0, theorem_export(), set()), (1, 0))
        self.assertEqual(self.ledger.check_batch(1, theorem_export(40, erased=True), {"h"}), (0, 1))

    def test_same_statement_name_and_type_with_changed_definition(self):
        self.ledger.check_batch(0, theorem_export(), set())
        with self.assertRaisesRegex(ValueError, "changes def 'statement'"):
            self.ledger.check_batch(1, theorem_export(40, erased=True, definition="Q"), {"h"})

    def test_independently_checked_proofs_share_a_statement(self):
        self.ledger.check_batch(0, theorem_export(), set())
        self.assertEqual(self.ledger.check_batch(1, theorem_export(40, proof="p2"), set()), (1, 0))

    def test_early_references_and_an_erased_proof(self):
        root = {"root": "h", "decl_count": 6, "axioms": ["P", "p"],
                "has_sorryAx": False, "has_trustCompiler": False}
        with self.assertRaisesRegex(ValueError, "checker explanation disagrees"):
            self.ledger.check_batch(0, theorem_export(), set(), explanation={**root, "axioms": []})
        with self.assertRaisesRegex(ValueError, "6 declarations"):
            self.ledger.check_batch(0, theorem_export(), set(), explanation={**root, "decl_count": 5})
        self.ledger.check_batch(0, theorem_export(), set(), explanation=root)
        self.ledger.check_batch(1, theorem_export(40, proof="p2"), set())
        # The first full proof of h uses p. A separately checked proof uses p2.
        # Batch 2 presents h as an axiom and uses it to prove hUse.
        rows = theorem_export(erased=True).getvalue().splitlines()
        rows.extend(map(json.dumps, [
            {"in": 7, "str": {"pre": 0, "str": "hUse"}},
            {"ie": 6, "const": {"name": 5, "us": []}},
            {"thm": {"name": 7, "levelParams": [], "type": 5, "value": 6, "all": [7]}},
        ]))
        self.ledger.check_batch(2, io.StringIO("\n".join(rows)), {"h"},
                                explanation={**root, "root": "hUse", "decl_count": 7, "axioms": ["h", "P"]})
        used = {row[0] for row in self.ledger.db.execute("SELECT axiom FROM nonstandard_uses WHERE declaration=?",
                                                         (string_name("hUse"),))}
        self.assertEqual(used, {string_name("P"), string_name("p")})

    def test_cyclic_declaration_dependencies(self):
        graph = AxiomDependencies({})
        names = {k: graph.name(k) for k in ("ind", "ctor", "rec", "x", "y")}
        graph.declarations = {v: (k, "axiom" if k in ("x", "y") else "def", k) for k, v in names.items()}
        graph.inputs[names["ind"]] = (names["ctor"],)
        graph.inputs[names["ctor"]] = (names["ind"], names["x"])
        graph.inputs[names["rec"]] = (names["ind"], names["y"])
        graph.seeds = {names["x"]: 2, names["y"]: 4}
        self.assertEqual({key: mask for key, _, _, mask in graph.solve()},
                         {"ind": 2, "ctor": 2, "rec": 6, "x": 2, "y": 4})

    def test_independent_root_receipt(self):
        root = {"input_sha256": "input", "decl_count": 6, "root": "h",
                "root_type_hash": "82ccea880589ac47", "root_proof_hash": "d146b31867b1c1f0"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "b0000.root.json"
            path.write_text(json.dumps(root))
            check_reference_root(path, {**root, "verdict": "accepted"})
            for field, wrong in (("root_type_hash", root["root_proof_hash"]),
                                 ("root_proof_hash", None), ("decl_count", 5)):
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                    check_reference_root(path, {**root, field: wrong})

    def test_declaration_observation_across_backends(self):
        first = {"input_sha256": "input", "verdict": "accepted", "decl_count": 3, "root": "h",
                 "root_type_hash": "type", "root_proof_hash": "proof", "axioms": ["P", "Q"],
                 "has_sorryAx": False, "has_trustCompiler": False, "tcalc_steps": 24}
        second = {**first, "tcalc_steps": 7, "axioms": ["Q", "P"]}
        expected = observations(first, declaration_only=True)
        self.assertEqual(expected, observations(second, declaration_only=True))
        self.assertNotEqual(observations(first, declaration_only=False),
                            observations(second, declaration_only=False))
        for key, wrong in (("verdict", "rejected"), ("decl_count", 2), ("root", "g"),
                           ("input_sha256", "another-input"), ("root_type_hash", "different-type"),
                           ("root_proof_hash", None), ("axioms", ["P"]), ("has_sorryAx", True),
                           ("has_trustCompiler", True)):
            with self.subTest(field=key):
                self.assertNotEqual(expected, observations({**second, key: wrong}, declaration_only=True))
        with self.assertRaisesRegex(ValueError, "root_type_hash"):
            observations({k: v for k, v in first.items() if k != "root_type_hash"}, declaration_only=True)

    def test_owned_theorem_must_appear_in_full(self):
        self.ledger.check_batch(0, theorem_export(), set())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "owners.jsonl"
            path.write_text(json.dumps({"module": "Proofs", "count": 1, "rows": [["thm", ["h"]]]}))
            with self.assertRaisesRegex(ValueError, "exact planned module list"):
                owned_declarations(path, ["AnotherModule"])
            with self.assertRaisesRegex(ValueError, "owns thm 'h', exported as axiom"):
                self.ledger.check_batch(1, theorem_export(erased=True), {"h"}, owned_declarations(path, ["Proofs"]))
            self.assertEqual(self.ledger.check_batch(1, theorem_export(), set(),
                                                     owned_declarations(path, ["Proofs"])), (1, 0))

    def test_erasure_requires_an_earlier_accepted_batch(self):
        with self.assertRaisesRegex(ValueError, "no matching earlier full proof"):
            self.ledger.check_batch(0, theorem_export(erased=True), {"h"})
        self.ledger.check_batch(0, theorem_export(), set())
        with self.assertRaisesRegex(ValueError, "no matching earlier full proof"):
            self.ledger.check_batch(0, theorem_export(erased=True), {"h"})

    def test_import_only_export(self):
        meta = {"input_sha256": "test-input", "full_proofs": 0, "matched": 0}
        receipt = {"verdict": "accepted", "checker_backend": "tcalc-rules-compiled-c11",
                   "input_sha256": "test-input", "root": None, "root_type_hash": None,
                   "root_proof_hash": None, "decl_count": 0, "tcalc_steps": 0,
                   "axioms": [], "has_sorryAx": False, "has_trustCompiler": False}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "module.ndjson"
            path.write_text("")
            self.assertFalse(valid_for_export(receipt, meta, path, {"safe_consts": 0}))
            path.write_text('{"meta":{"format":{"version":"3.1.0"}}}\n{"ie":0,"sort":0}\n')
            self.assertTrue(valid_for_export(receipt, meta, path, {"safe_consts": 0}))
            self.assertFalse(valid_for_export(receipt, meta, path, {"safe_consts": 1}))
            path.write_text(theorem_export().getvalue())
            self.assertFalse(valid_for_export(receipt, meta, path, {"safe_consts": 0}))


if __name__ == "__main__":
    unittest.main()
