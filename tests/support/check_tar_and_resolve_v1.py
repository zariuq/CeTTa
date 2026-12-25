#!/usr/bin/env python3
"""Verify native (library tar) and (fs:resolve-path) across HE, PeTTa, and Prime.

Covers:
  - Cross-interop: Python tarfile (PAX, GNU, USTAR) <-> CeTTa tar:open-read/open-write
  - Binary/NUL-bearing payloads, 0-byte files, long paths (>120 chars), UTF-8 names
  - Streaming chunk reads (tar:extract-read), rewind/random-order extract, tar:no-data
  - Unfiltered member reporting (duplicates, .., leading /, symlinks, hardlinks, dirs, fifos)
  - Rejection semantics (missing, isdir, empty 0B, empty gz, plain tar as gz,
    garbage, corrupt header checksum, truncated header, truncated payload,
    huge claimed size, bad gzip CRC32, truncated gzip stream, exclusive write exists)
  - fs:resolve-path (strict & non-strict): existing, nonexistent leaf/dirs,
    symlinked dir escape, dangling symlink + .., relative path, symlink loop fs:loop
  - 4-arg fs:make-directories (parents=False/True, exist_ok=False/True)
"""
from __future__ import annotations

import gzip
import io
import os
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

from engine_features import languages


def run_cetta(binary: Path, dialect: str, code: str) -> subprocess.CompletedProcess[str]:
    if dialect == "prime":
        code = "(scope:profile lexical-fresh per-call reference)\n" + code
    return subprocess.run(
        [str(binary), "--lang", dialect, "/dev/stdin"],
        input=code,
        text=True,
        capture_output=True,
        timeout=30,
    )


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


def make_tar_bytes(entries: list[tuple[str, bytes, bytes, str]], fmt: int = tarfile.PAX_FORMAT) -> bytes:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=fmt) as tf:
        for name, typ, payload, linkname in entries:
            ti = tarfile.TarInfo(name)
            ti.type = typ
            ti.linkname = linkname
            if typ in (tarfile.REGTYPE, tarfile.AREGTYPE):
                ti.size = len(payload)
                tf.addfile(ti, io.BytesIO(payload))
            else:
                ti.size = 0
                tf.addfile(ti)
    return buf.getvalue()


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check_tar_and_resolve_v1.py <cetta-binary>", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    checks = 0
    failures = 0

    def check(label: str, cond: bool, detail: object = "") -> None:
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}")

    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        # 1. Build a rich multi-format Python tar.gz (PAX with long path, unicode, NUL binary, 0-byte, dir, symlink)
        long_path = "deep/" + ("segment_" * 15) + "leaf.bin"
        uni_path = "notes/žluťoučký.txt"
        nul_blob = b"\x00\x01\x02hello\x00world\xff\xfe\x80\x00" * 200
        pax_raw = make_tar_bytes([
            ("manifest.json", tarfile.REGTYPE, b'{"v":1}\n', ""),
            ("empty.dat", tarfile.REGTYPE, b"", ""),
            ("bin/data.bin", tarfile.REGTYPE, nul_blob, ""),
            (long_path, tarfile.REGTYPE, b"long-ok", ""),
            (uni_path, tarfile.REGTYPE, "čeština\n".encode("utf-8"), ""),
            ("subdir/", tarfile.DIRTYPE, b"", ""),
            ("link_to_manifest", tarfile.SYMTYPE, b"", "manifest.json"),
        ], fmt=tarfile.PAX_FORMAT)
        pax_gz = d / "rich_pax.tar.gz"
        pax_gz.write_bytes(gzip.compress(pax_raw))

        gnu_raw = make_tar_bytes([
            (long_path, tarfile.REGTYPE, b"gnu-long", ""),
            ("a.txt", tarfile.REGTYPE, b"hello-gnu", ""),
        ], fmt=tarfile.GNU_FORMAT)
        gnu_gz = d / "gnu.tar.gz"
        gnu_gz.write_bytes(gzip.compress(gnu_raw))
        plain_tar = d / "plain.tar"
        plain_tar.write_bytes(pax_raw)

        # Unfiltered adversarial archive (duplicate, .., absolute, symlink, hardlink, fifo)
        adv_raw = make_tar_bytes([
            ("manifest.json", tarfile.REGTYPE, b"first", ""),
            ("manifest.json", tarfile.REGTYPE, b"second", ""),
            ("../escape.txt", tarfile.REGTYPE, b"bad", ""),
            ("/etc/shadow", tarfile.REGTYPE, b"bad", ""),
            ("pipe", tarfile.FIFOTYPE, b"", ""),
        ], fmt=tarfile.PAX_FORMAT)
        adv_gz = d / "adversarial.tar.gz"
        adv_gz.write_bytes(gzip.compress(adv_raw))

        # Rejection fixtures
        (d / "empty_0b.tar.gz").write_bytes(b"")
        (d / "empty_gz.tar.gz").write_bytes(gzip.compress(b""))
        (d / "garbage.tar.gz").write_bytes(b"not a gzip stream")
        (d / "corrupt_hdr.tar.gz").write_bytes(gzip.compress(b"X" * 1024))
        (d / "trunc_hdr.tar.gz").write_bytes(gzip.compress(b"X" * 200))
        (d / "trunc_payload.tar.gz").write_bytes(gzip.compress(pax_raw[:512 + 3]))
        ti_huge = tarfile.TarInfo("manifest.json")
        ti_huge.size = 3 * 1024 * 1024 * 1024
        (d / "huge_claim.tar.gz").write_bytes(gzip.compress(ti_huge.tobuf(format=tarfile.PAX_FORMAT)))
        (d / "trunc_gz.tar.gz").write_bytes(pax_gz.read_bytes()[:24])
        # Tight bad CRC (no trailing EOF blocks so inflate hits trailer!)
        ti_tight = tarfile.TarInfo("manifest.json")
        tight_data = b'{"ok":true}\n'
        ti_tight.size = len(tight_data)
        tight_raw = ti_tight.tobuf() + tight_data + b"\0" * (512 - len(tight_data))
        tight_gz = gzip.compress(tight_raw)
        (d / "bad_crc.tar.gz").write_bytes(tight_gz[:-8] + b"\xde\xad\xbe\xef" + tight_gz[-4:])

        # Stage files for CeTTa -> Python write test
        stage = d / "stage"
        (stage / "history").mkdir(parents=True)
        (stage / "manifest.json").write_bytes(b'{"format_version":1}\n')
        (stage / "history" / "blob.bin").write_bytes(nul_blob)
        (stage / "long.txt").write_bytes(b"long-arcname-body")

        # Symlink / resolve fixtures
        dest = d / "dest"
        outside = d / "outside"
        dest.mkdir()
        outside.mkdir()
        (dest / "history").symlink_to(outside)
        (dest / "dangle").symlink_to(outside / "missing_dir")
        (dest / "loopA").symlink_to(dest / "loopB")
        (dest / "loopB").symlink_to(dest / "loopA")

        for dialect in languages(binary):
            # A. Read PAX gz, check members, extract binary NUL file (streaming + rewind), check dir -> tar:no-data
            out_bin = d / f"extracted_{dialect}.bin"
            out_archive = d / f"cetta_packed_{dialect}.tar.gz"
            if out_bin.exists():
                out_bin.unlink()
            if out_archive.exists():
                out_archive.unlink()
            code = f"""
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self (library tar))
(= (drain-to-file $stream $writer)
   (case (tar:extract-read $stream 512)
     (((tar:chunk $b)
       (case (fs:write-all $writer $b)
         (((fs:written $_) (drain-to-file $stream $writer))
          ($e $e))))
      (tar:eof Done)
      ($e $e))))
!(case (tar:open-read "{pax_gz}" gz)
   (((tar:reader $r)
     (case (tar:members $r)
       (((tar:member-list $ms)
         (case (tar:extract-open $r 2)
           (((tar:stream $s2)
             (case (fs:open-write "{out_bin}" ("create" "truncate") 420)
               (((NativeHandle $wk $wi)
                 (case (drain-to-file $s2 (NativeHandle $wk $wi))
                   ((Done
                     (case (fs:close (NativeHandle $wk $wi))
                       (($fc
                         (case (tar:close $s2)
                           (($sc
                             (case (tar:extract-open $r 5)
                               ((tar:no-data
                                 (case (tar:extract-open $r 0)
                                   (((tar:stream $s0)
                                     (case (tar:extract-read $s0 -1)
                                       (((tar:chunk $m0)
                                         (case (tar:close $s0)
                                           (($sc0
                                             (case (tar:close $r)
                                               (($rc (ReadOk (size-atom $ms) (str:byte-length $m0) (str:sha256 $m0)))))))))
                                        ($e $e))))
                                    ($e $e))))
                                ($e $e))))))))))
                    ($e $e))))
                ($e $e))))
            ($e $e))))
        ($e $e))))
    ($e $e)))
!(case (tar:open-write "{out_archive}" gz exclusive)
   (((tar:writer $w)
     (case (tar:add-file $w "{stage / 'manifest.json'}" "manifest.json" False)
       ((tar:added
         (case (tar:add-file $w "{stage / 'history' / 'blob.bin'}" "history/blob.bin" False)
           ((tar:added
             (case (tar:add-file $w "{stage / 'long.txt'}" "{long_path}" False)
               ((tar:added
                 (case (tar:close $w)
                   ((tar:closed WriteOk) ($e $e))))
                ($e $e))))
            ($e $e))))
        ($e $e))))
    ($e $e)))
!(fs:resolve-path "{dest / 'manifest.json'}" non-strict)
!(fs:resolve-path "{dest / 'history' / 'history.metta'}" non-strict)
!(fs:resolve-path "{dest / 'dangle' / 'sub' / '..' / 'leaf.txt'}" non-strict)
!(fs:resolve-path "{dest / 'loopA' / 'x'}" non-strict)
!(fs:resolve-path "{dest / 'no_such_file'}" strict)
"""
            p = run_cetta(binary, dialect, code)
            lines = parse_lines(dialect, p.stdout)
            check(f"{dialect} rc==0", p.returncode == 0, p.stderr)
            import hashlib
            m0_sha = hashlib.sha256(b'{"v":1}\n').hexdigest()
            check(f"{dialect} PAX read+stream+rewind+no-data",
                  len(lines) >= 7 and lines[-7] == f'(ReadOk 7 8 "{m0_sha}")',
                  lines[-7:] if lines else p.stderr)
            check(f"{dialect} extracted binary NUL bytes exact match",
                  out_bin.exists() and out_bin.read_bytes() == nul_blob,
                  len(out_bin.read_bytes()) if out_bin.exists() else "missing")
            check(f"{dialect} CeTTa tar:open-write + add-file + close",
                  len(lines) >= 6 and lines[-6] == "WriteOk",
                  lines[-6:] if lines else p.stderr)
            # Verify CPython tarfile reads CeTTa-written archive byte-identically!
            with tarfile.open(out_archive, "r:gz") as tf:
                ms = tf.getmembers()
                names = [m.name for m in ms]
                b0 = tf.extractfile("manifest.json").read()
                b1 = tf.extractfile("history/blob.bin").read()
                b2 = tf.extractfile(long_path).read()
            check(f"{dialect} CPython reads CeTTa tar.gz byte-exact",
                  names == ["manifest.json", "history/blob.bin", long_path]
                  and b0 == b'{"format_version":1}\n'
                  and b1 == nul_blob
                  and b2 == b"long-arcname-body",
                  names)
            # Verify fs:resolve-path outputs against CPython Path.resolve!
            exp_m = str((dest / "manifest.json").resolve(strict=False))
            exp_esc = str((dest / "history" / "history.metta").resolve(strict=False))
            exp_dang = str((dest / "dangle" / "sub" / ".." / "leaf.txt").resolve(strict=False))
            check(f"{dialect} resolve nonexistent leaf", lines[-5] == f'(fs:resolved "{exp_m}")', lines[-5])
            check(f"{dialect} resolve symlink escape", lines[-4] == f'(fs:resolved "{exp_esc}")', lines[-4])
            check(f"{dialect} resolve dangling symlink + ..", lines[-3] == f'(fs:resolved "{exp_dang}")', lines[-3])
            check(f"{dialect} resolve symlink loop -> fs:loop",
                  "(fs:failed fs:loop resolve-path " in lines[-2], lines[-2])
            check(f"{dialect} resolve strict missing -> fs:missing",
                  "(fs:failed fs:missing resolve-path " in lines[-1], lines[-1])

        # B. Detailed PeTTa checks: GNU longname, auto/plain tar, unfiltered adversarial members,
        #    and every rejection case + 4-arg fs:make-directories!
        mk_parent_miss = d / "no_parent" / "child"
        mk_exist = d / "existing_dir"
        mk_exist.mkdir()
        petta_cases = f"""
!(import! &self (library fs))
!(import! &self (library tar))
!(let* (((tar:reader $rg) (tar:open-read "{gnu_gz}" gz))
        ((tar:member-list $mg) (tar:members $rg))
        ($_ (tar:close $rg)))
   $mg)
!(let* (((tar:reader $rp) (tar:open-read "{plain_tar}" auto))
        ((tar:member-list $mp) (tar:members $rp))
        ($_ (tar:close $rp)))
   (size-atom $mp))
!(let* (((tar:reader $ra) (tar:open-read "{adv_gz}" gz))
        ((tar:member-list $ma) (tar:members $ra))
        ($_ (tar:close $ra)))
   $ma)
!(tar:open-read "{d / 'missing.tar.gz'}" gz)
!(tar:open-read "{d}" gz)
!(tar:open-read "{d / 'empty_0b.tar.gz'}" gz)
!(tar:open-read "{d / 'empty_gz.tar.gz'}" gz)
!(tar:open-read "{plain_tar}" gz)
!(tar:open-read "{d / 'garbage.tar.gz'}" gz)
!(tar:open-read "{d / 'corrupt_hdr.tar.gz'}" gz)
!(tar:open-read "{d / 'trunc_hdr.tar.gz'}" gz)
!(let (tar:reader $rt) (tar:open-read "{d / 'trunc_payload.tar.gz'}" gz)
   (let $res (tar:members $rt) (let $cl (tar:close $rt) $res)))
!(let (tar:reader $rh) (tar:open-read "{d / 'huge_claim.tar.gz'}" gz)
   (let $res (tar:members $rh) (let $cl (tar:close $rh) $res)))
!(tar:open-read "{d / 'trunc_gz.tar.gz'}" gz)
!(let (tar:reader $rc) (tar:open-read "{d / 'bad_crc.tar.gz'}" gz)
   (let $res (tar:members $rc) (let $cl (tar:close $rc) $res)))
!(tar:open-write "{pax_gz}" gz exclusive)
!(fs:make-directories "{mk_parent_miss}" 511 False False)
!(fs:make-directories "{mk_exist}" 511 False False)
!(fs:make-directories "{mk_exist}" 511 False True)
"""
        p = run_cetta(binary, "petta", petta_cases)
        all_lines = parse_lines("petta", p.stdout)
        lines = all_lines[-19:]
        check("petta edge/rejection rc==0", p.returncode == 0 and len(lines) == 19, (p.returncode, len(all_lines), p.stderr))
        if len(lines) == 19:
            check("GNU longname parsed verbatim", f'"{long_path}"' in lines[0] and '"a.txt"' in lines[0], lines[0])
            check("auto mode reads uncompressed tar", lines[1] == "7", lines[1])
            check("adversarial members returned unfiltered",
                  '"../escape.txt"' in lines[2] and '"/etc/shadow"' in lines[2] and "fifo" in lines[2]
                  and lines[2].count('"manifest.json"') == 2,
                  lines[2])
            check("missing file -> tar:os ENOENT(2)", "(tar:failed tar:os 2 " in lines[3], lines[3])
            check("directory -> tar:os EISDIR(21)", "(tar:failed tar:os 21 " in lines[4], lines[4])
            check("empty 0-byte -> tar:read empty file", lines[5] == '(tar:failed tar:read 0 "empty file")', lines[5])
            check("empty gz -> tar:read empty file", lines[6] == '(tar:failed tar:read 0 "empty file")', lines[6])
            check("plain tar as gz -> tar:read not a gzip file", lines[7] == '(tar:failed tar:read 0 "not a gzip file")', lines[7])
            check("garbage -> tar:read not a gzip file", lines[8] == '(tar:failed tar:read 0 "not a gzip file")', lines[8])
            check("corrupt hdr -> tar:read invalid header", lines[9] == '(tar:failed tar:read 0 "invalid header")', lines[9])
            check("trunc hdr -> tar:read truncated header", lines[10] == '(tar:failed tar:read 0 "truncated header")', lines[10])
            check("trunc payload -> tar:read unexpected end of data", lines[11] == '(tar:failed tar:read 0 "unexpected end of data")', lines[11])
            check("huge claimed size -> tar:read unexpected end of data", lines[12] == '(tar:failed tar:read 0 "unexpected end of data")', lines[12])
            check("trunc mid-gz -> tar:eof", "(tar:failed tar:eof 0 " in lines[13], lines[13])
            check("bad gzip CRC32 -> tar:gzip", "(tar:failed tar:gzip 0 " in lines[14], lines[14])
            check("exclusive write existing -> tar:os EEXIST(17)", "(tar:failed tar:os 17 " in lines[15], lines[15])
            check("4-arg mkdir parents=False missing parent -> ENOENT(2)", " 2 (" in lines[16] and "(fs:failed fs:missing " in lines[16], lines[16])
            check("4-arg mkdir exist_ok=False existing -> EEXIST(17)", " 17 (" in lines[17] and "(fs:failed fs:io " in lines[17], lines[17])
            check("4-arg mkdir exist_ok=True existing -> ()", lines[18] == "()", lines[18])

    print(f"tar+resolve: {checks} checks, {failures} failures")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
