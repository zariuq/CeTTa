"""Run the module compiler and read the terms of a Transform program."""
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[2]
TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()"]+')


def trees(text):
    stack = [[]]
    for token in TOKEN.findall(text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    if len(stack) != 1:
        raise ValueError("unclosed term in Transform output")
    return stack[0]


def compile_module(binary, work, module, theory, expected=None, *,
                   invalid=None, strategy=None, destination=None, limit=40):
    dest = destination or work / f"{theory}.tcalc"
    dest.unlink(missing_ok=True)
    cmd = [binary, "--lang", "petta", "--profile", "extended", "--no-results",
           ROOT / "tools/compile_module.metta", dest, ROOT / module, theory]
    if strategy is not None:
        cmd.append(strategy)
    result = subprocess.run(cmd, text=True, capture_output=True, timeout=limit, cwd=ROOT)
    if invalid is not None:
        # A reader limitation, an open question, or an accidental match in
        # the source text cannot establish a formation error.
        reason, detail = invalid
        where = list(map(json.dumps, detail)) if isinstance(detail, tuple) else json.dumps(detail)
        assert result.returncode == 1 and not result.stderr and not dest.exists(), result
        assert trees(result.stdout) == [["gslt:invalid", json.dumps(reason), where]], result
        return
    assert result.returncode == 0 and not result.stderr and dest.is_file(), result
    program = dest.read_text()
    check_program(program, module, theory, expected)
    return program


def check_program(program, module, theory, expected=None):
    forms = trees(program)
    allowed = {"transform", "step", "native-binder", "space", "collection", "normal-carrier", "normal-cancel"}
    assert all(f[0] in allowed for f in forms), program[:500]
    names = [f[1] for f in forms if f[0] == "transform"]
    assert names and len(set(names)) == len(names), (theory, names)
    if expected is not None:
        assert len(names) == expected, (theory, len(names))
    print(f"{Path(module).stem}.{theory} compiled to {len(names)} transforms")
