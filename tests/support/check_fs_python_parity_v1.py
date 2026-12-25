#!/usr/bin/env python3
"""Verify fs:resolve-path's three modes, fs:read-link, fs:exists on a NUL
path, fs:fd-copy-acl and system:platform across HE, PeTTa and Prime against
CPython: os.path.realpath (strict and not), Path.resolve(strict=False),
os.readlink, os.path.exists and sys.platform, and the access ACL that
Python code copies between two open files.

usage: check_fs_python_parity_v1.py <cetta-binary>
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from engine_features import languages

ACL = "system.posix_acl_access"


def run_cetta(binary: Path, dialect: str, code: str) -> subprocess.CompletedProcess[str]:
    if dialect == "prime":
        code = "(scope:profile lexical-fresh per-call reference)\n" + code
    return subprocess.run([str(binary), "--lang", dialect, "/dev/stdin"], input=code,
                          text=True, capture_output=True, timeout=60)


def parse_lines(dialect: str, stdout: str) -> list[str]:
    out = []
    for line in stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if dialect in ("he", "prime") and s.startswith("[") and s.endswith("]"):
            s = s[1:-1].strip()
        out.append(s)
    return out


def text(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


RESOLVED = re.compile(r'^\(fs:resolved "(.*)"\)$')
FAILED = re.compile(r'^\(fs:failed (\S+) (\S+) "(.*?)" (\d+) ')


def expect_realpath(path: str, strict: bool):
    try:
        return ("resolved", os.path.realpath(path, strict=strict))
    except OSError as e:
        return ("failed", e.filename, e.errno)


def expect_path_resolve(path: str):
    try:
        return ("resolved", str(Path(path).resolve(strict=False)))
    except RuntimeError:
        # Python 3.12 raises RuntimeError("Symlink loop from %r") naming the
        # unresolved path, which os.path.realpath returns.
        import errno
        return ("failed", os.path.realpath(path), errno.ELOOP)


def observed(line: str):
    m = RESOLVED.match(line)
    if m:
        return ("resolved", m.group(1))
    m = FAILED.match(line)
    if m:
        return ("failed", m.group(3), int(m.group(4)))
    return ("unparsed", line)


def acl(path: Path):
    try:
        return os.getxattr(path, ACL, follow_symlinks=False)
    except OSError:
        return None


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    # Python 3.13 changed Path.resolve and realpath on symbolic-link cycles;
    # the natives follow 3.12.
    if sys.version_info[:2] != (3, 12):
        print(f"fs python parity: ERROR, oracle must be Python 3.12 (got {sys.version.split()[0]})", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    dialects = languages(binary)
    checks = failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(os.path.realpath(tmp))
        (d / "file.txt").write_text("x")
        (d / "sub").mkdir()
        os.symlink("file.txt", d / "rel")
        os.symlink(str(d / "file.txt"), d / "abs")
        os.symlink("self", d / "self")
        os.symlink("cyc2", d / "cyc1")
        os.symlink("cyc1", d / "cyc2")
        os.symlink("mid", d / "chain")
        os.symlink("back", d / "mid")
        os.symlink("mid", d / "back")
        os.symlink("self2", d / "sub" / "self2")
        os.symlink("sub/self2/tail", d / "deep")
        os.symlink(str(d / "cyc1") + "/inner", d / "into")
        paths = [d / "rel", d / "abs", d / "missing" / "x", d / "rel" / "..",
                 d / "self", d / "self" / "x", d / "cyc1" / "x" / "y", d / "cyc1" / ".." / "file.txt",
                 d / "chain", d / "chain" / "z", d / "deep" / "z", d / "into" / "more",
                 d / "self" / ".." / "rel"]
        cases = []
        for p in paths:
            cases.append((f"keep-cycles {p.relative_to(d)}", f"!(fs:resolve-path {text(str(p))} keep-cycles)",
                          expect_realpath(str(p), False)))
            cases.append((f"non-strict {p.relative_to(d)}", f"!(fs:resolve-path {text(str(p))} non-strict)",
                          expect_path_resolve(str(p))))
            cases.append((f"strict {p.relative_to(d)}", f"!(fs:resolve-path {text(str(p))} strict)",
                          expect_realpath(str(p), True)))
        link_cases = []
        for name in ("rel", "abs", "self", "file.txt", "missing"):
            p = d / name
            try:
                want = ("target", os.readlink(p))
            except OSError as e:
                want = ("failed", str(p), e.errno)
            link_cases.append((name, f"!(fs:read-link {text(str(p))})", want))

        acl_ok = subprocess.run(["setfacl", "-m", f"u:{os.getuid()}:r", str(d / "file.txt")],
                                capture_output=True).returncode == 0
        acl_forms = ""
        if acl_ok:
            for name in ("acl-src", "acl-dst", "plain-src", "inherited-dst"):
                (d / name).write_text(name)
            subprocess.run(["setfacl", "-m", f"u:{os.getuid()}:r", str(d / "acl-src")], check=True)
            subprocess.run(["setfacl", "-b", str(d / "acl-dst")], check=True)
            subprocess.run(["setfacl", "-b", str(d / "plain-src")], check=True)
            subprocess.run(["setfacl", "-m", f"u:{os.getuid()}:r", str(d / "inherited-dst")], check=True)

        for dialect in dialects:
            if acl_ok:
                for name, mode in (("acl-dst", 0o640), ("inherited-dst", 0o644)):
                    subprocess.run(["setfacl", "-b", str(d / name)], check=True)
                    os.chmod(d / name, mode)
                subprocess.run(["setfacl", "-m", f"u:{os.getuid()}:r", str(d / "inherited-dst")], check=True)
                acl_forms = f"""
!(let* (($s (fs:open-at cwd {text(str(d / 'acl-src'))} read () 0))
        ($t (fs:open-at cwd {text(str(d / 'acl-dst'))} read () 0)))
   (fs:fd-copy-acl $s $t))
!(let* (($s (fs:open-at cwd {text(str(d / 'plain-src'))} read () 0))
        ($t (fs:open-at cwd {text(str(d / 'inherited-dst'))} read () 0)))
   (fs:fd-copy-acl $s $t))
"""
            code = "!(import! &self (library fs))\n!(import! &self (library str))\n!(import! &self (library system))\n"
            code += "\n".join(form for _, form, _ in cases) + "\n"
            code += "\n".join(form for _, form, _ in link_cases) + "\n"
            code += "!(fs:exists (str:from-python-codepoints (97 0 98)))\n"
            code += "!(fs:exists " + text(str(d / "file.txt")) + ")\n"
            code += "!(system:platform)\n"
            code += acl_forms
            p = run_cetta(binary, dialect, code)
            check(f"{dialect} rc==0", p.returncode == 0, p.stderr[-400:])
            # The imports answer () or true; no case does, and the first case
            # answers an fs: term.
            lines = [l for l in parse_lines(dialect, p.stdout) if l != "()"]
            while lines and lines[0] in ("true", "True"):
                lines.pop(0)
            want_count = len(cases) + len(link_cases) + 3 + (2 if acl_ok else 0)
            check(f"{dialect} line count", len(lines) == want_count, (len(lines), want_count, lines[-6:], p.stderr[-300:]))
            if len(lines) != want_count:
                continue
            i = 0
            for label, _, want in cases:
                got = observed(lines[i])
                check(f"{dialect} resolve {label}", got == want, (got, want))
                i += 1
            for name, _, want in link_cases:
                line = lines[i]
                if want[0] == "target":
                    check(f"{dialect} read-link {name}", line == f"(fs:link-target {text(want[1])})", (line, want))
                else:
                    m = FAILED.match(line)
                    check(f"{dialect} read-link {name} fails as os.readlink",
                          bool(m) and m.group(3) == want[1] and int(m.group(4)) == want[2], (line, want))
                i += 1
            check(f"{dialect} exists of a NUL path is False", lines[i] in ("False", "false"), lines[i])
            check(f"{dialect} exists of a file is True", lines[i + 1] in ("True", "true"), lines[i + 1])
            check(f"{dialect} system:platform is sys.platform", lines[i + 2] == text(sys.platform), (lines[i + 2], sys.platform))
            i += 3
            if acl_ok:
                check(f"{dialect} fd-copy-acl answers", lines[i] == "fs:acl-copied" and lines[i + 1] == "fs:acl-copied",
                      lines[i:i + 2])
                check(f"{dialect} an extended ACL is copied", acl(d / "acl-dst") == acl(d / "acl-src") is not None,
                      (acl(d / "acl-dst"), acl(d / "acl-src")))
                check(f"{dialect} an ACL the source lacks is removed", acl(d / "inherited-dst") is None,
                      acl(d / "inherited-dst"))

    print(f"fs python parity: {checks} checks ({', '.join(dialects)}), {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
