"""Cross-check a Transform firing against a recording and its independent proof reader."""

import json
from pathlib import Path
import subprocess

from guest_derivations import display, forms


ROOT = Path(__file__).resolve().parents[2]
COMPILER = ROOT / "tools/compile_module.metta"


def emit(binary, module, theory, target, *options):
    """Invoke the command used by clients. Never accept a stale image."""
    target.unlink(missing_ok=True)
    result = subprocess.run([binary, "--no-results", "--lang", "petta", COMPILER,
                             target, module, theory, *options],
                            cwd=ROOT, capture_output=True, text=True, timeout=180)
    if result.returncode:
        assert not target.exists(), (target, result.stderr)
        return False, (result.stdout + result.stderr).strip()
    assert not result.stderr and target.is_file(), (result.stdout, result.stderr)
    image = target.read_text()
    verify_program(image, checked="--checked" in options)
    return True, image


def verify_program(image, *, checked=False):
    parsed = forms(image)
    assert any(node[0] == "transform" for node in parsed), image[:240]
    heads = {node[0] for node in parsed}
    data = {"step", "native-binder", "transform", "space", "collection", "normal-carrier", "normal-cancel"}
    # A ports guard reads the object's types at admission, including inside binders.
    if checked:
        data.update(("result-sort", "congruence", "object-signature", "telescope"))
    assert not heads - data, (heads - data, image[:240])


def project(binary, module, theory, target, projection, lang):
    """Read the same source through the public compiler library."""
    assert projection in ("transform", "recording", "with-proofs")
    target.unlink(missing_ok=True)
    code = f'''!(import! &self "lib/tcalc_gslt_transform.metta")
!(import! &self fs)
!(println! (case (gslt:compile-{projection} {json.dumps(str(module))} {json.dumps(theory)} LNil)
   (((Compiled $rules $frames $text)
     (let () (fs:write {json.dumps(str(target))} $text) (compiled $rules $frames)))
    ($bad $bad))))'''
    result = subprocess.run([binary, "--lang", lang, "--profile", "extended", "--no-results", "-e", code],
                            cwd=ROOT, capture_output=True, text=True, timeout=180)
    assert not result.returncode and not result.stderr, (lang, projection, result.stderr[:400])
    [row] = forms(result.stdout)
    assert row[0] == "compiled" and len(row) == 3 and target.is_file(), (lang, projection, row)
    image = target.read_text()
    verify_program(image)
    assert sum(r[0] == "transform" for r in forms(image)) == int(row[1]) + int(row[2]), row
    return image


def observe(binary, program, request, budget):
    proc = subprocess.run([binary, "--lang", "tcalc", "--profile", f"budget={budget}", "/dev/stdin"],
                          input=program + "\n" + request + "\n", cwd=ROOT,
                          text=True, capture_output=True, timeout=90)
    assert not proc.returncode and not proc.stderr, (request[:200], proc.returncode, proc.stderr[:400])
    header, *outcomes, summary = forms(proc.stdout)
    assert header[0] == "interpretation" and summary[0] == "explored", (request, header, summary)
    assert all(row and row[0] == "outcome" for row in outcomes), (request, outcomes)
    return outcomes, dict(summary[1:])


def selected(binary, program, request, budget):
    """Only a singleton answer is a completed call. Preserve failed residual branches."""
    outcomes, summary = observe(binary, program, request, budget)
    assert summary["finished"] == "true" and summary["cycle"] == "false", (request, summary)
    for row in outcomes:
        assert len(row) >= 2, (request, row)
        answers = [item for item in row[1:] if isinstance(item, tuple) and item[:1] == ("answer",)]
        if answers:
            assert len(row) == 2, (request, row)
            yield answers[0][1:]


def request(head, arguments, values):
    return display(("goal", (head, *arguments), ("@", ("answer", *values))))


def recorded(binary, recorder, reader, statement, outputs, budget):
    """Bind the derivation after the inputs. The checker receives it before all operands."""
    [claim] = forms(statement)
    head, *inputs = claim
    width = outputs[head]
    if inputs and isinstance(inputs[-1], tuple) and inputs[-1][0] == "out":
        _, *values = inputs.pop()
        assert len(values) == width, (statement, width)
    else:
        values = [f"$r{i}" for i in range(width)]
    slots = ["$proof", *values]
    job = request(head, [*inputs, *slots], slots)
    for proof, *fields in selected(binary, recorder, job, budget):
        assert len(fields) == width and isinstance(proof, tuple) and proof, (statement, proof, fields)
        assert proof[0].startswith('"proof:'), proof
        question = request(head, [proof, *inputs, *fields], ["ok"])
        assert list(selected(binary, reader, question, budget)) == [("ok",)], (statement, proof, fields)
        yield tuple(fields)
