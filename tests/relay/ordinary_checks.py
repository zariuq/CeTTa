"""Running Relay programs and decoding the printed observations in these tests."""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import subprocess
import tempfile
from typing import Any


ROOT = Path(__file__).resolve().parents[2]


class CheckFailure(RuntimeError):
    pass


CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckFailure(f"FAIL: {msg}")


def datum_key(value: Any) -> Any:
    # Python equates False with 0 and True with 1, including inside
    # tuples and dictionary keys. Keep the atom kind at every depth.
    if isinstance(value, (tuple, list)):
        return type(value), tuple(map(datum_key, value))
    return type(value), value


def check_eq(actual: Any, expected: Any, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if datum_key(actual) != datum_key(expected):
        raise CheckFailure(
            f"FAIL: {msg}\n  expected: {expected!r}\n  actual:   {actual!r}"
        )


# ---------------------------------------------------------------------------
# Total S-expression parser for Relay outputs
# ---------------------------------------------------------------------------

def tokenize_sexp(text: str) -> list[str]:
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch in "()[]":
            tokens.append(ch)
            i += 1
        elif ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                elif text[j] == '"':
                    j += 1
                    closed = True
                    break
                else:
                    j += 1
            if not closed:
                raise CheckFailure(f"unterminated string literal at index {i}")
            tokens.append(text[i:j])
            i = j
        else:
            j = i
            while j < n and (not text[j].isspace()) and text[j] not in "()[]":
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def parse_sexps(text: str) -> list[Any]:
    tokens = tokenize_sexp(text)
    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise CheckFailure("unexpected EOF in S-expression")
        tok = tokens[pos]
        pos += 1
        if tok in ("(", "["):
            close = ")" if tok == "(" else "]"
            items: list[Any] = []
            while pos < len(tokens) and tokens[pos] != close:
                items.append(parse_one())
            if pos >= len(tokens) or tokens[pos] != close:
                raise CheckFailure(f"unclosed {tok!r} in S-expression")
            pos += 1
            return tuple(items)
        if tok in (")", "]"):
            raise CheckFailure(f"unexpected closing token {tok!r}")
        if tok.startswith('"') and tok.endswith('"'):
            return tok  # A printed string and a symbol can have the same spelling.
        if tok == "True":
            return True
        if tok == "False":
            return False
        try:
            return int(tok)
        except ValueError:
            return tok

    out: list[Any] = []
    while pos < len(tokens):
        out.append(parse_one())
    return out


def run_relay_file(
    binary: Path,
    path: Path,
    extra_args: list[str] | None = None,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    cmd = [str(binary), "--lang", "relay"]
    if extra_args:
        cmd.extend(extra_args)
    cmd.append(str(path))
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
        timeout=90,
    )
    if proc.returncode != 0:
        raise CheckFailure(
            f"cetta exited with {proc.returncode}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    rows: list[Any] = []
    unit_lines = 0
    for line in proc.stdout.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        parsed = parse_sexps(stripped)
        if len(parsed) != 1 or not isinstance(parsed[0], tuple):
            raise CheckFailure(f"unexpected Relay output line: {stripped!r}")
        items = parsed[0]
        if items == ((),):
            unit_lines += 1
            continue
        for item in items:
            check(item != (), f"unexpected unit item () in non-unit line: {stripped!r}")
            rows.append(item)
    if expected_unit_lines is not None:
        check_eq(unit_lines, expected_unit_lines, f"expected {expected_unit_lines} unit lines from {path.name}")
    return rows


def run_relay_snippet(
    binary: Path,
    source: str,
    extra_args: list[str] | None = None,
    expected_unit_lines: int | None = None,
) -> list[Any]:
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".metta", encoding="utf-8", delete=True
    ) as tf:
        tf.write(source)
        tf.flush()
        return run_relay_file(
            binary,
            Path(tf.name),
            extra_args=extra_args,
            expected_unit_lines=expected_unit_lines,
        )


def tagged_dict(section: tuple[Any, ...], expected_tag: str) -> dict[str, tuple[Any, ...]]:
    check(len(section) >= 1 and section[0] == expected_tag, f"expected {expected_tag}, got {section!r}")
    out: dict[str, tuple[Any, ...]] = {}
    for entry in section[1:]:
        check(isinstance(entry, tuple) and len(entry) >= 1, f"malformed entry {entry!r} in {expected_tag}")
        key = str(entry[0])
        check(key not in out, f"duplicate field {key!r} in {expected_tag}")
        out[key] = entry[1:]
    return out


def nat_sexp(n: int) -> Any:
    res: Any = "zero"
    for _ in range(n):
        res = ("succ", res)
    return res


def multiset(items: Any) -> Counter:
    return Counter(map(datum_key, items))
