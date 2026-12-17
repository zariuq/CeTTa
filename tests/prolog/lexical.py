"""Run Ciao's parsing and lexing inputs against the native strict REPL.

The upstream file specifies some results as prefixes of an interactive
session. Compare the requested bindings independently of their display
order. Keep alternate quote, escape and exponent spellings visible.
"""
import re
import select
import subprocess
import sys
from pathlib import Path

exe = Path(sys.argv[1]).resolve()
source = Path(sys.argv[2]) / "src" / "iso_tests_parsig_lexing_tests.txt"
command = [exe, "--lang", "prolog", "--profile", "iso-strict", "--repl"]
entries = source.read_text().split("TEST: ")[1:]


def session(text):
    result = subprocess.run(command, input=text, capture_output=True, text=True,
                            timeout=10, check=True)
    return result.stdout, result.stderr


def waits(goal):
    # First confirm startup. An unfinished sentence should produce no reply
    # until more input arrives, even if an error is eventually reported.
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as process:
        process.stdin.write(b"true.\n")
        for reply in [b"true ;\n", b"false.\n"]:
            if not select.select([process.stdout], [], [], 10)[0]:
                raise TimeoutError("REPL did not flush its initial response")
            assert process.stdout.readline() == reply
        process.stdin.write((goal + "\n\n").encode())
        ready, _, _ = select.select([process.stdout, process.stderr], [], [], 0.2)
        process.communicate(timeout=10)
        return not ready


def spelling(text):
    text = re.sub(r"\\x([0-9a-fA-F]+)\\", lambda m: chr(int(m[1], 16)), text)
    text = re.sub(r"\\([0-7]+)\\", lambda m: chr(int(m[1], 8)), text)
    return text.replace("\\'", "''").replace("e+", "e")


def bindings(text):
    return text.strip().removesuffix(".").replace(" = ", "=").replace("('')", "''")


def check(goal, init, expected):
    if expected == "<waits/>":
        return waits(goal)
    # Ciao sends each initialization to the toplevel separately. Some
    # deliberately raise an operator permission error before the real test.
    prefix = "".join(term + "\n" for term in init)
    before, errors = session(prefix) if prefix else ("", "")
    out, err = session(prefix + goal + "\n")
    assert out.startswith(before) and err.startswith(errors)
    out, err = out[len(before):], err[len(errors):]
    if expected == "<syntax_err>" or expected.startswith("<string>syntax"):
        return "syntax_error(" in err
    if expected == "<fails>":
        return not err and out == "false.\n"
    if expected == "<succeeds>":
        return not err and out.endswith(" ;\nfalse.\n")
    assert expected.startswith("<string>") and expected.endswith("</string>")
    want = expected[8:-9]
    if want.startswith("p._e."):
        operation = "modify" if "(m." in want else "create"
        culprit = want.split(",", 2)[2].strip()[:-1]
        return f"permission_error({operation},operator,{culprit})" in err
    if err or not out.endswith(" ;\nfalse.\n"):
        return False
    answer = out.removesuffix(" ;\nfalse.\n")
    if want.startswith(" "):
        actual, expected = bindings(answer), bindings(want)
        if expected.endswith(","):
            return actual.startswith(expected)
        return sorted(actual.split(", ")) == sorted(expected.split(", "))
    # Anonymous variable spellings vary. Test the sharing relation.
    variables = r"\+\((_\w+),(_\w+)\)"
    if match := re.fullmatch(variables, want):
        actual = re.fullmatch(variables, answer.removesuffix("true"))
        return actual and (match[1] == match[2]) == (actual[1] == actual[2])
    alternatives = re.split(r" or\s+", want)
    if any(answer.startswith(option) for option in alternatives):
        return True
    if any(spelling(answer).startswith(spelling(option)) for option in alternatives):
        return "alternate"
    return False


failed, alternate = [], []
for entry in entries:
    label = entry.splitlines()[0]
    init = re.findall(r"Init   : <string>(.*?)</string>", entry, re.S)
    goal = re.search(r"Input  : <string>(.*?)</string>", entry, re.S)[1]
    result = check(goal, init, entry.split("Output : ", 1)[1].strip())
    if not result:
        failed.append(label)
    elif result == "alternate":
        alternate.append(label)
if not entries or failed:
    raise SystemExit(f"Unmatched Ciao lexical examples {failed}")
print(f"PASS: {len(entries)} Ciao lexical cases, equivalent spellings in {alternate}")
