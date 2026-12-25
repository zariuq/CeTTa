#!/usr/bin/env python3
"""Exercise the effect admission of reached rules through live edits."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


SETUP = """
!(bind! &events (new-space))
(= (events) &events)
(= (touch one) plain)
(= (wrapper $key) (touch $key))
!(collapse (wrapper one))
"""
CALL = """
!(collapse (wrapper one))
!(collapse (match &events saw saw))
"""
DIRECTED = "(=% (touch one) (let $_ (add-atom &events saw) extra))"
# These rules stand in an imported file.  A file's names for spaces are its
# own, so its rule asks the program for the space it writes to.
ALIAS_RULES = """
(=e touch imported)
(=% (imported one)
    (let $space (events) (let $_ (add-atom $space saw) imported-answer)))
"""


def run(cetta, profile, code, reference):
    args = [cetta, "--quiet", "--lang", "he"]
    if profile:
        args += ["--profile", profile]
    return subprocess.run(
        [*args, "-e", code],
        env={**os.environ, "CETTA_PREPARED_PURE_DEBUG": "1",
             "CETTA_PREPARED_PURE_REFERENCE": "1" if reference else "0"},
        text=True,
        capture_output=True,
        timeout=30,
        check=True,
    )


def compare(cetta, profile, program, expected):
    normal = run(cetta, profile, program, reference=False)
    reference = run(cetta, profile, program, reference=True)
    assert normal.stdout.splitlines() == expected, normal.stdout
    assert normal.stdout == reference.stdout, reference.stdout
    notes = [
        line for line in normal.stderr.splitlines()
        if "call=(wrapper one)" in line and "precheck" in line
    ]
    if profile == "extended":
        assert any("effect=2 defined=1" in line for line in notes), notes
        assert all("program compilation failed" not in line for line in notes), notes
    else:
        assert all("effect=2 defined=1" not in line for line in notes), notes


def check_threaded_dispatch(cetta):
    def run(body, worker="worker"):
        code = f"""
(=e proxy {worker})
(=% ({worker} good) {body})
!(collapse (hyperpose ((proxy good) (proxy good))))
"""
        output = subprocess.run(
            [cetta, "--lang", "he", "--profile", "extended", "--num-threads", "2",
             "--emit-runtime-stats", "-e", code],
            text=True, capture_output=True, check=True, timeout=30,
        )
        assert output.stdout.splitlines() == ["[(answer answer)]"], output.stdout
        return {
            fields[1]: int(fields[2])
            for line in output.stderr.splitlines()
            if (fields := line.split()) and fields[0] == "runtime-counter"
        }

    # Admission is observable independently of which worker wins a race.
    for head in ("worker", "worker!"):
        pure = run("answer", head)
        assert pure["hyperpose-threaded-run"] > 0
    barrier = run("(let $_ (module-inventory!) answer)")
    assert barrier["hyperpose-cooperative-fallback"] > 0
    assert barrier["parallel-persistent-episode-attempt"] == 0
    print("PASS: threaded admission sees a barrier through an aliased directional rule")


def main():
    cetta = sys.argv[1]
    if "--threads" in sys.argv[2:]:
        check_threaded_dispatch(cetta)
        return
    local = f"{SETUP}!(add-atom &self {DIRECTED}){CALL}!(remove-atom &self {DIRECTED}){CALL}"
    compare(cetta, "extended", local, ["[(plain)]", "[(plain extra)]", "[(saw)]", "[(plain)]", "[(saw)]"])
    compare(cetta, None, local, ["[(plain)]", "[(plain)]", "[(plain)]"])
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "extension.metta"
        source.write_text(ALIAS_RULES, encoding="utf-8")
        compare(cetta, "extended", f'{SETUP}!(import! &self "{source}"){CALL}',
                ["[(plain)]", "[(plain imported-answer)]", "[(saw)]"])
    print("PASS: effect analysis sees profile-selected rules, local edits and imported alias bodies")


if __name__ == "__main__":
    main()
