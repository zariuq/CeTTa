"""Run upstream verification goals from a trusted SWI-Prolog/bench checkout.

Use the original sources in fresh processes. No module transformation
or foreign libraries are needed. See docs/prolog.txt for the revision.
"""
from pathlib import Path
import subprocess
import sys

exe = Path(sys.argv[1]).resolve()
programs = Path(sys.argv[2]) / "programs"
examples = """
    boyer browse chat_parser chrlike crypt datastruct derive divide10 fast_mu
    meta meta_qsort nreverse ops8 poly_10 prover qsort queens_8 query reducer
    rules sendmore serialise sieve symbolic tak times10 zebra
""".split()
# These two use grammar rules, which the first part of the standard lacks.
grammars = ["flatten", "simple_analyzer"]

for profile, names in (("iso", examples + grammars), ("iso-strict", examples)):
    for name in names:
        cmd = [exe, "--lang", "prolog", "--profile", profile, "--query",
               "once(verify),write(ok),nl,halt.", programs / f"{name}.pl"]
        result = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True,
                                text=True, timeout=60)
        if result.returncode or result.stdout != "ok\n" or result.stderr:
            raise SystemExit((profile, name, result.returncode, result.stdout, result.stderr))
    print(f"PASS: {len(names)} application checks in {profile}")
