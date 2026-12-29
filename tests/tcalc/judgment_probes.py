"""Proof terms and stage calls used by the judgment projection controls."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from direct_observations import Probe, labels, one, native
from guest_transform import NO_RUN, label_of, render, run
from transform_program import ROOT

HERE = Path(__file__).resolve().parent
IMPORT = f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_every_proof.metta"))})'


def proof(label, *fields):
    return [json.dumps("proof:" + label), *fields]


def alpha(value, bound=()):
    """Compare proof terms modulo display names, retaining every argument and citation."""
    if isinstance(value, str):
        if value in bound:
            return ("bound", bound.index(value))
        if value.startswith("^") and value[1:].isdigit():
            return ("bound", int(value[1:]))
        return value
    if len(value) == 2 and isinstance(value[0], str) and (value[0] == "lam" or value[0].endswith(".")):
        name = None if value[0] == "lam" else value[0][:-1]
        return ("lambda", alpha(value[1], (name, *bound)))
    return tuple(alpha(part, bound) for part in value)


def same(left, right):
    assert alpha(left) == alpha(right), (render(left), render(right))


def derivation(receipt):
    row = one(receipt) if isinstance(receipt, str) else receipt
    if row[0] == "found":
        row = row[-1]
    if row[0] == "Transported":
        row = row[1]
    kind, conclusion, body = row
    assert kind == "derivation" and conclusion[0] == "conclusion" and body[0] == "by", row
    assert len(conclusion) == len(body) == 2
    return conclusion[1], body[1]


def observed(receipt, claim=None):
    row = one(receipt)
    assert row[0] == "found" and len(row) == 5 and row[1][0] == "probe-at", row
    assert row[2][0] == "judgment-at" and row[3][0] == "visit", row
    conclusion, body = derivation(row)
    if claim is not None:
        same(conclusion, one(claim))
    return body


def changed(receipt, mutation):
    row = deepcopy(one(receipt))
    body = derivation(row)[1]
    mutation(body)
    assert alpha(row) != alpha(one(receipt)), "the mutation did not change the proof"
    return render(row)


def checked(result, name):
    row = one(result)
    assert row[0] == "Ok" and label_of(row[1][0]) == name, row


def invalid(response):
    row = one(response)
    assert len(row) == 3 and row[0] == "gslt:invalid", row


def linked(items):
    result = []
    while items != "LNil":
        tag, value, items = items
        assert tag == "LCons", tag
        result.append(value)
    return result


def group(report, rank, extent):
    tag, height, status, work, items = one(report)
    assert tag == "FamilyAt" and height == str(rank) and status == extent and int(work) > 0, report[:360]
    values = linked(items)
    assert len(set(map(alpha, values))) == len(values), values
    return values


def receiving(claim, term):
    head, *arguments = one(claim)
    return f'(goal {render([head, term, *arguments])} (@ (answer yes)))'


def listing(source, theory, library="LNil"):
    return f'{json.dumps(str(source))} {json.dumps(theory)} {library}'


PROJECT = '''
(= (inspect:project $file $theory $library $direction $modes $height)
   (case (gslt:read-theory-file $file $theory $library)
     (((gslt:theory-document $name $value $_)
       (gslt:proof-projection $name $value $direction $modes $height))
      ($bad $bad))))
(= (inspect:actions $stage $library)
   (case (gslt:compile-probe-stage $stage $library)
     (((Ok (StageProgram $_ $_2 $actions)) $actions) ($bad $bad))))
'''


class Harness:
    def __init__(self, binary, modules, work):
        self.binary = binary.resolve(strict=True)
        self.modules = modules.resolve(strict=True)
        self.work = work.resolve()
        self.work.mkdir(exist_ok=True, parents=True)
        self.timeout = 150

    def evaluate(self, label, setup, *calls):
        path = self.work / f"{label}.metta"
        path.write_text("\n".join([IMPORT, PROJECT, setup, *[f"!{call}" for call in calls], ""]))
        result = subprocess.run([self.binary, path], cwd=ROOT, capture_output=True, text=True, timeout=self.timeout)
        path.with_suffix(".out").write_text(result.stdout)
        lines = result.stdout.splitlines()
        assert result.returncode == 0 and not result.stderr, (label, result.stderr[-400:], lines[-1:])
        assert lines and lines[0] == "true" and len(lines) == len(calls) + 1, (label, lines[:3])
        return lines[1:]

    def images(self, label, setup, requests):
        paths, calls = [], []
        for i, request in enumerate(requests):
            path = self.work / f"{label}-{i}.tcalc"
            paths.append(path)
            calls.append(f'''(case {request}
  (((Compiled $rules $n $text) (let () (fs:write {json.dumps(str(path))} $text) (built $rules $n)))
   ($bad $bad)))''')
        messages = self.evaluate(label, setup, *calls)
        images = []
        for path, message in zip(paths, messages, strict=True):
            result = one(message)
            assert result[0] == "built" and len(result) == 3, (label, message[:400])
            page = path.read_text()
            names = labels(page, int(result[1]) + int(result[2]))
            assert names and run(self.binary, page, "", 10000, limit=30).fault == NO_RUN, (label, path.name)
            images.append(page)
        return images

    def probe(self, name, budget=35000, order="shortest"):
        return Probe(self.binary, self.work / name, budget, 40, None, name, order)

    def verify(self, name, page, claim, term, valid=True):
        request = receiving(claim, term)
        probe = self.probe(name)
        if valid:
            return probe.witness("check", page, request)
        probe.require("negative", page, request, False)

    def exhaust(self, name, page, question, budget=35000):
        self.probe(name).save("exhaust", page, question)
        rows, status = native(self.binary, page, question, budget, 40)
        assert status["finished"] == "true", (name, status)
        answers = []
        for line in rows:
            mode, item = one(line)
            assert mode == "outcome"
            if item[0] == "answer":
                answers.append(item[1])
            else:
                assert item[0] in ("under", "goal", "return-values", "well", "inspect", "lookup"), line
        return answers
