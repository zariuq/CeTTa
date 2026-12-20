"""Check the shared declaration environment of accepted Lean 3.1.0 exports."""

import hashlib
import json
from array import array
from collections import deque


def fingerprint(tag, *parts):
    digest = hashlib.sha256(tag.encode() + b"\0")
    for value in parts:
        data = value if isinstance(value, bytes) else str(value).encode()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    return digest.digest()


def string_name(*parts):
    key = fingerprint("anonymous")
    for part in parts:
        key = fingerprint("str", key, part)
    return key


STANDARD_AXIOMS = {string_name("propext"), string_name("Classical", "choice"), string_name("Quot", "sound")}


def owned_declarations(path, modules):
    expected = {}
    seen_modules = []
    with path.open("rb") as stream:
        for line in stream:
            spec = json.loads(line)
            seen_modules.append(spec["module"])
            if spec["count"] != len(spec["rows"]):
                raise ValueError(f"incorrect declaration count for {spec['module']}")
            for kind, parts in spec["rows"]:
                key = fingerprint("anonymous")
                for part in parts:
                    if isinstance(part, str):
                        key = fingerprint("str", key, part)
                    elif type(part) is int and part >= 0:
                        key = fingerprint("num", key, part)
                    else:
                        raise ValueError(f"invalid Lean name segment in {spec['module']}")
                if key in expected and expected[key][0] != kind:
                    raise ValueError(f"incompatible owners for {parts!r}")
                expected[key] = (kind, spec["module"], parts)
    if seen_modules != modules:
        raise ValueError(f"{path.name} does not cover the exact planned module list")
    return expected


class ExportTerms:
    """Resolve file-local table indices before comparing declarations across files."""

    def __init__(self):
        self.names = {0: fingerprint("anonymous")}
        self.spellings = {0: ""}
        self.levels = {0: fingerprint("zero")}
        self.exprs = {}

    def primitive(self, row):
        if "in" in row:
            read = self.name
        elif "il" in row:
            read = self.level
        elif "ie" in row:
            read = self.expression
        else:
            return False
        if len(row) != 2:
            raise ValueError("a primitive table entry must have an index and one constructor")
        read(row)
        return True

    def name(self, row):
        index = row["in"]
        tag = "str" if "str" in row else "num"
        entry = row[tag]
        parent = entry["pre"]
        value = entry["str"] if tag == "str" else entry["i"]
        self.names[index] = fingerprint(tag, self.names[parent], value)
        prefix = self.spellings[parent]
        self.spellings[index] = (prefix + "." if prefix else "") + str(value)

    def level(self, row):
        if "succ" in row:
            value = fingerprint("succ", self.levels[row["succ"]])
        elif "param" in row:
            value = fingerprint("param", self.names[row["param"]])
        else:
            tag = "max" if "max" in row else "imax"
            left, right = row[tag]
            value = fingerprint(tag, self.levels[left], self.levels[right])
        self.levels[row["il"]] = value

    def expression(self, row):
        tag, data = next((k, v) for k, v in row.items() if k != "ie")
        expr = self.exprs
        if tag in ("bvar", "natVal", "strVal"):
            value = fingerprint(tag, data)
        elif tag == "sort":
            value = fingerprint(tag, self.levels[data])
        elif tag == "const":
            value = fingerprint(tag, self.names[data["name"]], *(self.levels[u] for u in data["us"]))
        elif tag == "app":
            value = fingerprint(tag, expr[data["fn"]], expr[data["arg"]])
        elif tag in ("lam", "forallE"):
            # Bound variables refer to de Bruijn indices. Their source spellings
            # and elaborator hints do not enter the kernel judgment.
            value = fingerprint(tag, expr[data["type"]], expr[data["body"]])
        elif tag == "letE":
            value = fingerprint(tag, expr[data["type"]], expr[data["value"]], expr[data["body"]])
        elif tag == "proj":
            value = fingerprint(tag, self.names[data["typeName"]], data["idx"], expr[data["struct"]])
        elif tag == "mdata":
            value = expr[data["expr"]]
        else:
            raise ValueError(f"unknown Lean expression {tag}")
        expr[row["ie"]] = value

    def declaration(self, value):
        resolved = {}
        for field, payload in value.items():
            if field in ("name", "induct", "ctor"):
                resolved[field] = self.names[payload].hex()
            elif field in ("levelParams", "all", "ctors"):
                resolved[field] = [self.names[n].hex() for n in payload]
            elif field in ("type", "value", "rhs"):
                resolved[field] = self.exprs[payload].hex()
            elif field == "rules":
                resolved[field] = [self.declaration(rule) for rule in payload]
            else:
                resolved[field] = payload
        return resolved


class AxiomDependencies:
    """Resolve constant references after reading the batch, including recursive blocks.

    An expression can mention a name before its declaration appears in the file.
    Each vertex inherits the union of its inputs' axiom sets. A later declaration
    fills the existing name vertex, so every earlier reference observes its body.
    """

    def __init__(self, axioms):
        self.inputs = [()]  # Vertex zero has no dependencies.
        self.expr = {}
        self.names = {}
        self.declarations = {}
        self.seeds = {}
        self.axioms = axioms
        self.root = None
        self.units = 0

    def name(self, key):
        vertex = self.names.get(key)
        if vertex is None:
            vertex = self.names[key] = len(self.inputs)
            self.inputs.append(())
        return vertex

    def join(self, left, right):
        if not right or left == right:
            return left
        if not left:
            return right
        vertex = len(self.inputs)
        self.inputs.append((left, right))
        return vertex

    def expression(self, terms, row):
        expr = self.expr
        if "const" in row:
            vertex = self.name(terms.names[row["const"]["name"]])
        elif "proj" in row:
            e = row["proj"]
            vertex = self.join(self.name(terms.names[e["typeName"]]), expr[e["struct"]])
        elif "app" in row:
            e = row["app"]
            vertex = self.join(expr[e["fn"]], expr[e["arg"]])
        elif "lam" in row or "forallE" in row:
            e = row["lam"] if "lam" in row else row["forallE"]
            vertex = self.join(expr[e["type"]], expr[e["body"]])
        elif "letE" in row:
            e = row["letE"]
            vertex = self.join(expr[e["type"]], self.join(expr[e["value"]], expr[e["body"]]))
        elif "mdata" in row:
            vertex = expr[row["mdata"]["expr"]]
        elif any(tag in row for tag in ("sort", "bvar", "natVal", "strVal")):
            vertex = 0
        else:
            raise ValueError(f"unknown axiom dependency in expression {row['ie']}")
        expr[row["ie"]] = vertex

    def declaration(self, terms, kind, value, seed):
        key = terms.names[value["name"]]
        vertex = self.name(key)
        spelling = terms.spellings[value["name"]]
        if vertex in self.declarations:
            raise ValueError(f"duplicate declaration of {spelling!r}")
        self.declarations[vertex] = (key, kind, spelling)
        refs = [self.expr[value["type"]]]
        if kind in ("def", "thm", "opaque"):
            refs.append(self.expr[value["value"]])
        elif kind == "inductive":
            refs.extend(self.name(terms.names[n]) for n in value["ctors"])
        elif kind == "recursor":
            for rule in value["rules"]:
                refs.extend((self.name(terms.names[rule["ctor"]]), self.expr[rule["rhs"]]))
        self.inputs[vertex] = tuple(ref for ref in refs if ref)
        if seed:
            self.seeds[vertex] = seed

    def reachable(self, root):
        pending = [root]
        seen = bytearray(len(self.inputs))
        while pending:
            vertex = pending.pop()
            if not seen[vertex]:
                seen[vertex] = 1
                yield vertex
                pending.extend(self.inputs[vertex])

    def presented_explanation(self):
        if self.root is None:
            spelling, raw = None, []
        else:
            _, _, spelling = self.declarations[self.root]
            raw = sorted(self.declarations[v][2] for v in self.reachable(self.root)
                         if v in self.declarations and self.declarations[v][1] in ("axiom", "erased"))
        return {"root": spelling, "decl_count": self.units, "axioms": raw, "has_sorryAx": "sorryAx" in raw,
                "has_trustCompiler": "Lean.trustCompiler" in raw}

    def solve(self):
        # Bit zero denotes an unresolved constant. The remaining bits identify
        # genuine axioms, including those behind earlier accepted erasures.
        missing = {v: key for key, v in self.names.items() if v not in self.declarations}
        self.seeds.update(dict.fromkeys(missing, 1))
        head = array("q", [-1]) * len(self.inputs)
        user, link = array("q"), array("q")
        for vertex, dependencies in enumerate(self.inputs):
            for dep in dependencies:
                user.append(vertex)
                link.append(head[dep])
                head[dep] = len(user) - 1
        masks = [0] * len(self.inputs)
        queued = bytearray(len(self.inputs))
        work = deque(self.seeds)
        for vertex, mask in self.seeds.items():
            masks[vertex] = mask
            queued[vertex] = 1
        while work:
            vertex = work.popleft()
            queued[vertex] = 0
            edge = head[vertex]
            while edge >= 0:
                other = user[edge]
                updated = masks[other] | masks[vertex]
                if updated != masks[other]:
                    masks[other] = updated
                    if not queued[other]:
                        queued[other] = 1
                        work.append(other)
                edge = link[edge]
        for vertex, (key, kind, spelling) in self.declarations.items():
            if masks[vertex] & 1:
                absent = next(missing[v] for v in self.reachable(vertex) if v in missing)
                raise ValueError(f"{spelling!r} uses an undeclared constant with name digest {absent.hex()}")
            yield key, kind, spelling, masks[vertex]


class DeclarationLedger:
    def __init__(self, connection):
        self.db = connection
        self.db.execute("CREATE TABLE IF NOT EXISTS declarations "
                        "(name BLOB PRIMARY KEY, kind TEXT, signature BLOB, body BLOB, batch INTEGER) WITHOUT ROWID")
        self.db.execute("CREATE TABLE IF NOT EXISTS axioms "
                        "(name BLOB PRIMARY KEY, spelling TEXT, bit INTEGER UNIQUE) WITHOUT ROWID")
        self.db.execute("CREATE TABLE IF NOT EXISTS proof_dependencies "
                        "(name BLOB PRIMARY KEY, mask BLOB) WITHOUT ROWID")
        self.db.execute("CREATE TABLE IF NOT EXISTS nonstandard_uses "
                        "(axiom BLOB, declaration BLOB, kind TEXT, PRIMARY KEY(axiom,declaration)) WITHOUT ROWID")

    def check_batch(self, batch, source, erased, owned=None, explanation=None):
        terms = ExportTerms()
        dependencies = AxiomDependencies(dict(self.db.execute("SELECT name,bit FROM axioms")))
        seen_erased = set()
        proofs = 0
        with self.db:
            for line in source:
                row = json.loads(line)
                if terms.primitive(row):
                    if "ie" in row:
                        dependencies.expression(terms, row)
                    continue
                if set(row) == {"meta"}:
                    continue
                if "inductive" in row:
                    block = row["inductive"]
                    for group, kind in (("types", "inductive"), ("ctors", "constructor"), ("recs", "recursor")):
                        for value in block[group]:
                            self.record(terms, batch, kind, value, erased, seen_erased, owned, dependencies)
                    lead = block["types"][0]
                else:
                    kind, value = next(iter(row.items()))
                    if kind not in ("thm", "axiom", "def", "opaque", "quot"):
                        raise ValueError(f"unknown Lean declaration {kind}")
                    self.record(terms, batch, kind, value, erased, seen_erased, owned, dependencies)
                    proofs += kind == "thm"
                    lead = value
                dependencies.root = dependencies.name(terms.names[lead["name"]])
                dependencies.units += 1
            missing = erased - seen_erased
            if missing:
                raise ValueError(f"batch {batch} omitted {len(missing)} listed erased statements")
            if owned:
                raise ValueError(f"batch {batch} omitted {len(owned)} owned declarations, including {next(iter(owned.values()))}")
            del terms
            dependencies.expr.clear()
            if explanation is not None:
                expected = dependencies.presented_explanation()
                observed = {key: explanation[key] for key in expected}
                observed["axioms"] = sorted(observed["axioms"])
                if expected != observed:
                    missing = set(expected["axioms"]) - set(observed["axioms"])
                    extra = set(observed["axioms"]) - set(expected["axioms"])
                    raise ValueError(f"checker explanation disagrees for {expected['root']!r} "
                                     f"({expected['decl_count']} declarations, reported {observed['root']!r} "
                                     f"and {observed['decl_count']}, missing {sorted(missing)[:5]}, "
                                     f"extra {sorted(extra)[:5]})")
            self.record_dependencies(dependencies)
        return proofs, len(seen_erased)

    def record_dependencies(self, dependencies):
        unusual = {bit: key for key, bit in dependencies.axioms.items() if key not in STANDARD_AXIOMS}
        unusual_mask = sum(1 << b for b in unusual)
        for key, kind, _, mask in dependencies.solve():
            if kind == "thm":
                packed = mask.to_bytes((mask.bit_length() + 7) // 8, "little")
                # Erasures replay the first full proof recorded for this statement.
                self.db.execute("INSERT OR IGNORE INTO proof_dependencies VALUES (?,?)", (key, packed))
            if kind != "erased":
                bits = mask & unusual_mask
                while bits:
                    bit = bits & -bits
                    axiom = unusual[bit.bit_length() - 1]
                    if axiom != key:
                        self.db.execute("INSERT OR IGNORE INTO nonstandard_uses VALUES (?,?,?)",
                                        (axiom, key, kind))
                    bits ^= bit

    def dependency_summary(self):
        return [{"axiom": spelling, "name_sha256": key.hex(), "declarations": total, "theorems": theorems}
                for key, spelling, total, theorems in self.db.execute(
                    "SELECT a.name,a.spelling,count(*),sum(u.kind='thm') FROM nonstandard_uses u "
                    "JOIN axioms a ON a.name=u.axiom GROUP BY a.name ORDER BY a.spelling,a.name")]

    def record(self, terms, batch, kind, value, erased, seen_erased, owned, dependencies):
        index = value["name"]
        name, spelling = terms.names[index], terms.spellings[index]
        if owned is not None and name in owned:
            expected, module, _ = owned.pop(name)
            if kind != expected:
                raise ValueError(f"{module} owns {expected} {spelling!r}, exported as {kind}")
        signature = fingerprint("signature", terms.exprs[value["type"]],
                                *(terms.names[n] for n in value["levelParams"]))
        prior = self.db.execute("SELECT kind, signature, body, batch FROM declarations WHERE name=?", (name,)).fetchone()
        if kind == "axiom" and spelling in erased:
            if (value["isUnsafe"] or spelling in seen_erased or prior is None or prior[0] != "thm"
                    or prior[1] != signature or prior[3] >= batch):
                raise ValueError(f"batch {batch} has no matching earlier full proof for {spelling!r}")
            saved = self.db.execute("SELECT mask FROM proof_dependencies WHERE name=?", (name,)).fetchone()
            if saved is None:
                raise ValueError(f"earlier full proof has no axiom receipt for {spelling!r}")
            dependencies.declaration(terms, "erased", value, int.from_bytes(saved[0], "little"))
            seen_erased.add(spelling)
            return
        declaration = terms.declaration(value)
        if kind == "thm":
            # Each full proof is checked in its own batch. The exported
            # theorem interface is its statement by Lean's proof irrelevance.
            # The input digest still identifies the particular proof checked.
            del declaration["value"]
        encoded = json.dumps(declaration, sort_keys=True, separators=(",", ":")).encode()
        body = fingerprint(kind, encoded)
        if prior is None:
            self.db.execute("INSERT INTO declarations VALUES (?,?,?,?,?)", (name, kind, signature, body, batch))
        elif prior[:3] != (kind, signature, body):
            raise ValueError(f"batch {batch} changes {kind} {spelling!r} recorded in batch {prior[3]}")
        seed = 0
        if kind == "axiom":
            if name not in dependencies.axioms:
                bit = len(dependencies.axioms) + 1
                self.db.execute("INSERT INTO axioms VALUES (?,?,?)", (name, spelling, bit))
                dependencies.axioms[name] = bit
            seed = 1 << dependencies.axioms[name]
        dependencies.declaration(terms, kind, value, seed)
