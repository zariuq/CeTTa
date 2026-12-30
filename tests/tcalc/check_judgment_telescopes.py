#!/usr/bin/env python3
"""A dependent sequent and its proof travel between judgment observations."""

import argparse
import json
from pathlib import Path
import subprocess

from check_authored_judgments import compile_theory, query
from check_contextual_gslt import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("judgment_telescopes.module").resolve(strict=True)
    library = source.parents[2] / "lib/tcalc_gslt_transform.metta"
    forward = work / "forward.tcalc"
    backward = work / "backward.tcalc"
    relocated = work / "relocated.tcalc"
    driver = work / "judgment-telescopes.metta"
    driver.write_text("\n".join([
        f'!(import! &self {json.dumps(str(library))})',
        compile_theory(source, "Data", forward),
        *(f'''!(case (gslt:compile-inferences-observing {json.dumps(str(source))} "{theory}" LNil
                    (("view" (2 0)) ("copied" (2 0))))
           (((Compiled $rules $frames $text)
              (let $saved (fs:write {json.dumps(str(destination))} $text) (compiled "{label}" $rules $frames)))
            ($bad $bad)))''' for theory, label, destination in (
                ("Data", "Backwards", backward), ("Relocated", "Relocated", relocated),
            )),
        compile_theory(source, "WrongIndex", work / "wrong.tcalc"),
        compile_theory(source, "AnySort", work / "any-sort.tcalc"),
        compile_theory(source, "CrossedSorts", work / "crossed.tcalc"),
        "",
    ]))
    observed = run(binary, driver).splitlines()
    assert observed[1:4] == ['(compiled "Data" 5 0)', '(compiled "Backwards" 5 0)',
                             '(compiled "Relocated" 7 0)'], observed
    assert observed[4].startswith('(gslt:invalid "a judgment argument has the wrong sort"'), observed
    assert observed[5] == '(compiled "AnySort" 1 0)', observed
    assert observed[6].startswith('(gslt:invalid "incompatible sorts" ((lbl inference "Crossed")'), observed

    written = forward.read_text()
    permuted = backward.read_text()
    assert '(mode copied (in 0) (out 1 2) (telescope ' in written, written
    assert '(mode copied (in 2 0) (out 1) (telescope ' in permuted, permuted
    assert '(Pi ("TagValue" n) (v. (Pi ("Certificate" n v)' in permuted, permuted

    zero = '("Zero")'
    one = f'("Succ" {zero})'
    tag = f'("Tag" {one})'
    other_tag = f'("OtherTag" {one})'
    certificate = f'("Cert" {one} {tag})'
    sequent = f'(arguments {one} {tag} {certificate})'
    for label, program, receiver, fields, right, wrong in (
        ("index", written, permuted, one, f'{tag} {certificate}', f'{other_tag} {certificate}'),
        ("certificate", permuted, written, f'{certificate} {one}', tag, other_tag),
    ):
        statuses, trace = query(binary, work, label, program, f'(derive copied {fields})',
                                f'(query copied {fields} (out {right}))', f'(query copied {fields} (out {wrong}))')
        assert statuses == ['(queried copied answered)'] * 2 + ['(queried copied refused)'], trace
        [receipt] = [line for line in trace if line.startswith('(derivation ')]
        assert '(parents 1 1)' in receipt and receipt.count(sequent) == 2, receipt
        _, replay = query(binary, work, f"{label}-replay", receiver, f'(read-judgment {receipt})')
        if label == "index":
            forward_receipt = receipt
            claim = f'(copied (arguments {certificate} {one}) (arguments {tag}))'
        else:
            assert receipt == forward_receipt, (receipt, forward_receipt)
            claim = f'(copied (arguments {one}) (arguments {tag} {certificate}))'
        assert replay == [f'(judgment-proof checked {claim})'], replay

    legacy = forward_receipt.replace(sequent, f'(arguments {one}) (arguments {tag} {certificate})')
    _, checked = query(binary, work, "legacy-replay", written, f'(read-judgment {legacy})')
    assert checked == [f'(judgment-proof checked {claim})'], checked

    for program, receiver, direction in ((written, permuted, "forward"), (permuted, written, "permuted")):
        for kind in ("scoped", "assumed"):
            label = f"{kind}-{direction}"
            statuses, trace = query(binary, work, label, program, f'(derive {kind})')
            assert statuses == [f'(queried {kind} answered)'], trace
            [receipt] = [line for line in trace if line.startswith('(derivation ')]
            if kind == "assumed":
                assert '(assumption ' in receipt and '(hypothesis 0 0 (arguments @0 ("Tag" @0)' in receipt, receipt
                if direction == "forward":
                    assumed_receipt = receipt
            _, replay = query(binary, work, f"{label}-replay", receiver, f'(read-judgment {receipt})')
            assert replay[0].startswith('(judgment-proof checked '), replay

    driver = work / "transport-telescopes.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(library.with_name("tcalc_gslt_transport.metta")))})
(= (route) (gslt:compile-inference-route {json.dumps(str(source))} "Data" "Relocate" LNil))
!(gslt:transport-transform-proof (route) {forward_receipt} "")
!(gslt:transport-transform-proof (route) {assumed_receipt} "")
''')
    images = run(binary, driver).splitlines()
    assert len(images) == 3 and all(line.startswith('(Transported ') for line in images[1:]), images
    assert '("Origin")' in images[1] and '(hypothesis 1 2 (arguments @0' in images[2], images
    installed = relocated.read_text()
    assert '(Pi ("Payload" n) (v. (Pi ("Certificate" n v)' in installed, installed
    statuses, trace = query(binary, work, "same-spelling", installed, '(query before)')
    assert statuses == ['(queried before answered)'], trace
    assert '(before)' in installed and '(available ("Notice"))' in installed, installed
    for label, image in zip(("copied", "assumed"), images[1:]):
        proof = image.removeprefix('(Transported ')[:-1]
        _, checked = query(binary, work, f"relocated-{label}", installed, f'(read-judgment {proof})')
        assert checked[0].startswith(f'(judgment-proof checked ({label} '), checked

    statuses, trace = query(binary, work, "section", written,
                            f'(derive section {one} (x. ("Tag" x)) (out {tag}))',
                            f'(query section {one} (x. ("Tag" {zero})))')
    assert statuses == ['(queried section answered)', '(queried section refused)'], trace
    [receipt] = [line for line in trace if line.startswith('(derivation ')]
    _, checked = query(binary, work, "section-replay", written, f'(read-judgment {receipt})')
    assert checked[0].startswith('(judgment-proof checked '), checked

    build = 'view $n ("Tag" $n) ("Cert" $n ("Tag" $n))'
    pass_on = 'copied $n $v $c'
    assert build in written and pass_on in written, written
    invalid_parent = written.replace(build, 'view $n ("OtherTag" $n) ("Cert" $n ("Tag" $n))')
    invalid_parent = invalid_parent.replace(pass_on, 'copied $n ("Tag" $n) ("Cert" $n ("Tag" $n))')
    precise = f'(derive copied {one} (out {tag} {certificate}))'
    statuses, trace = query(binary, work, "ill-formed-parent", invalid_parent, precise)
    assert statuses == ['(queried copied refused)'] and all(not line.startswith('(answer') for line in trace), trace
    invalid = forward_receipt.replace(sequent, f'(arguments {one} {other_tag} {certificate})', 1)
    _, checked = query(binary, work, "ill-formed-parent-replay", invalid_parent, f'(read-judgment {invalid})')
    assert checked == ['(judgment-proof invalid)'], checked

    admission = '''
(mode visible (in $n))
(infer Visible (read (Result $n)) --- (visible $n))
(admit Record (read (submit $n)) (view $n $v $c) --- (Result $n))
'''
    for label, program, status in (("good", written, "published"), ("bad", invalid_parent, "refused")):
        statuses, trace = query(binary, work, f"{label}-admission", program + admission,
                                f'(fire submit {one})', f'(query visible {one})')
        assert f'(fired submit {status})' in trace, trace
        assert statuses == [f'(queried visible {"answered" if label == "good" else "refused"})'], trace

    statuses, trace = query(binary, work, "different-index", permuted, f'(query copied {certificate} {zero})')
    assert statuses == ['(queried copied refused)'] and all(not line.startswith('(answer') for line in trace), trace
    counterfeit = permuted.replace('(out 1) (telescope', '(out 0) (telescope', 1)
    malformed = work / "duplicate-port.tcalc"
    malformed.write_text(counterfeit)
    rejected = subprocess.run([binary, "--lang", "tcalc", malformed], text=True, capture_output=True)
    assert rejected.returncode == 2 and 'uses each zero-based port once' in rejected.stderr, rejected
    malformed = work / "short-sequent.tcalc"
    short_receipt = forward_receipt.replace(sequent, f'(arguments {one} {tag})', 1)
    malformed.write_text(permuted + f'\n(read-judgment {short_receipt})\n')
    rejected = subprocess.run([binary, "--lang", "tcalc", malformed], text=True, capture_output=True)
    assert rejected.returncode == 2 and 'invalid derivation node' in rejected.stderr, rejected
    print("Dependent judgment formation, scoped replay across observations and stages, and admission passed.")


if __name__ == "__main__":
    main()
