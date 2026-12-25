#!/usr/bin/env python3
"""Owned filesystem observations across the core-C language hosts."""
import argparse
import json
import os
import stat
from pathlib import Path
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "runtime/filesystem-v1-tests")
    parser.add_argument("--language", action="append", choices=("he", "petta", "prime"))
    args = parser.parse_args()
    binary, output = args.binary.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    empty, nested = output / "empty", output / "nested"
    empty.mkdir(exist_ok=True)
    nested.mkdir(exist_ok=True)
    data = output / "bytes"
    data.write_bytes(b"a\x00\xffz")
    large_data = output / "large-bytes"
    large_data.write_bytes(b"a\x00\xffz" * 16384)
    (nested / "first").write_bytes(b"first")
    (nested / "second").mkdir(exist_ok=True)
    link = output / "link"
    if not link.is_symlink():
        link.symlink_to("bytes")
    walk = output / "walk-exclusions"
    (walk / "keep").mkdir(parents=True, exist_ok=True)
    (walk / "keep/leaf").write_bytes(b"ordinary")
    (walk / "skip").mkdir(exist_ok=True)
    (walk / "skip/hidden").write_bytes(b"ordinary")
    target, links, cycle = output / "walk-target", output / "walk-links", output / "walk-cycle"
    for directory in (target, links, cycle): directory.mkdir(exist_ok=True)
    (target / "leaf").write_bytes(b"ordinary")
    if not (links / "alias").is_symlink(): (links / "alias").symlink_to("../walk-target")
    if not (cycle / "loop").is_symlink(): (cycle / "loop").symlink_to(".")
    aliases = output / "walk-aliases"
    aliases.mkdir(exist_ok=True)
    for name in ("first", "second"):
        if not (aliases / name).is_symlink(): (aliases / name).symlink_to("../walk-target")
    count = 0

    def run(language, name, source=None, path=None, *, cwd=ROOT, flags=(),
            inline=False, profile="extended"):
        nonlocal count
        if source is None:
            script = ROOT / "tests/filesystem_v1" / f"{name}.metta"
        else:
            script = output / f"{language}-{name}.metta"
            script.write_text(source, encoding="utf-8")
        command = [str(binary), "--lang", language]
        if language != "prime":
            command += ["--profile", profile]
        program = ["-e", script.read_text(encoding="utf-8")] if inline else [str(script)]
        result = subprocess.run(command + list(flags) + program +
                                ([str(path)] if path is not None else []),
                                cwd=cwd, capture_output=True, timeout=30)
        (output / f"{language}-{name}.stdout").write_bytes(result.stdout)
        (output / f"{language}-{name}.stderr").write_bytes(result.stderr)
        count += 1
        assert result.returncode == 0, (name, result.returncode, result.stdout, result.stderr)
        assert b"forbidden" not in result.stdout, (name, result.stdout)
        return result.stdout

    prefix = "!(import! &self fs)\n!(import! &self system)\n"
    # Prime is opt-in (ENABLE_LANG_PRIME=1): its lane runs in a binary built with it.
    prime = subprocess.run([str(binary), "--lang", "prime", "-e", "!(+ 1 2)"], capture_output=True)
    prime_built = b"Prime is not built into this binary" not in prime.stderr
    for language in args.language or ("he", "petta") + (("prime",) if prime_built else ()):
        if language == "he":
            fixture = ROOT / "tests/spec_profile_fs_extension.metta"
            source = fixture.read_text(encoding="utf-8")
            expected = fixture.with_suffix(".expected").read_bytes()
            for profile in ("he-compat", "he-dtt"):
                observed = run(language, f"native-results-{profile}", source, profile=profile)
                assert observed == expected, (profile, observed)
        staged, published = output / f"{language}-staged", output / f"{language}-published"
        staged.write_bytes(b"new\x00content")
        staged.chmod(0o640)
        published.write_bytes(b"old content")
        observed = run(language, "rename-replace", prefix +
            f'!(fs:rename {json.dumps(str(staged))} {json.dumps(str(published))})\n')
        assert b"fs:failed" not in observed and published.read_bytes() == b"new\x00content", observed
        assert not staged.exists() and published.stat().st_mode & 0o777 == 0o640
        observed = run(language, "rename-missing", prefix +
            f'!(fs:rename {json.dumps(str(staged))} {json.dumps(str(published))})\n')
        assert b"fs:failed fs:missing rename" in observed and published.read_bytes() == b"new\x00content", observed
        observed = run(language, "protocol_empty_data_positive", cwd=empty)
        assert b"(FsDelivered (EmptyBytes))" in observed and b"(FsComplete)" not in observed, observed
        observed = run(language, "protocol_end_positive", cwd=empty)
        assert b"(FsComplete)" in observed and b"(FsObserve (FsEnded))" in observed, observed
        observed = run(language, "protocol_unfinished_negative", cwd=empty)
        assert b"(FsPending)" in observed and b"(FsFailed (PermissionFault))" in observed, observed
        assert b"(FsUnfinished (Cancelled))" in observed and b"(FsComplete)" not in observed, observed
        assert b"LangDef:TermRejected" in observed, observed
        observed = run(language, "directory_empty_positive", path=empty)
        assert b"(DirectoryEmpty (fs:end 0) fs:closed)" in observed, observed
        # A computed operand reaches the native as its value. Retaining its
        # completed cell must neither restore its source nor repeat effects.
        source = prefix + '(= (filesystem:path) ' \
            + '(chain (println! path-computed-once) $_ (system:arg 0)))\n' \
            + '!(let $owner (fs:open-directory (filesystem:path)) ' \
            + '(let $end (fs:next-entry $owner) ' \
            + '(let $closed (fs:close $owner) (ComputedPath $end $closed))))\n'
        observed = run(language, "computed-path-once", source, path=empty)
        assert observed.count(b"path-computed-once") == 1, observed
        assert b"(ComputedPath (fs:end 0) fs:closed)" in observed, observed
        observed = run(language, "walk_exclusions_positive", path=walk)
        assert observed.count(b"fs:walk-entry") == 2 and b'"keep/leaf"' in observed, observed
        assert b'"skip"' not in observed and b"(fs:end 3) fs:closed" in observed, observed
        observed = run(language, "walk_links_positive", path=links)
        assert observed.count(b"fs:walk-entry") == 2 and b'"alias/leaf"' in observed, observed
        assert b"(fs:end 2) fs:closed" in observed, observed
        observed = run(language, "walk_closed_negative", path=walk)
        assert b"fs:failed fs:invalid-handle" in observed and b"fs:end" not in observed, observed
        source = prefix + f'!(let $owner (fs:walk-open {json.dumps(str(links))}) ' \
            + '(let $one (fs:walk-next $owner no-follow ()) ' \
            + '(let $end (fs:walk-next $owner no-follow ()) ' \
            + '(let $closed (fs:close $owner) (NoDirectoryLinks $one $end $closed)))))\n'
        observed = run(language, "walk-no-follow", source)
        assert observed.count(b"fs:walk-entry") == 1 and b"(fs:end 1) fs:closed" in observed, observed
        source = prefix + f'!(let $owner (fs:walk-open {json.dumps(str(cycle))}) ' \
            + '(let $one (fs:walk-next $owner follow ()) ' \
            + '(let $fault (fs:walk-next $owner follow ()) ' \
            + '(let $closed (fs:close $owner) (Cycle $one $fault $closed)))))\n'
        observed = run(language, "walk-ancestor-cycle", source)
        assert b"fs:failed fs:cycle walk-step" in observed and b"fs:end" not in observed, observed
        if language != "prime":
            observed = run(language, "walk_interrupted_negative", path=links)
            assert b"fs:walk-ready fs:closed" in observed and b"fs:end" not in observed, observed
            assert b"fs:walk-entry" not in observed, observed
            source = prefix + f'!(let $owner (fs:walk-open {json.dumps(str(aliases))}) ' \
                + '(let $a (fs:walk-next $owner follow ()) (let $b (fs:walk-next $owner follow ()) ' \
                + '(let $c (fs:walk-next $owner follow ()) (let $d (fs:walk-next $owner follow ()) ' \
                + '(let $end (fs:walk-next $owner follow ()) ' \
                + '(let $closed (fs:close $owner) (DistinctAliases $a $b $c $d $end $closed))))))))\n'
            observed = run(language, "walk-distinct-aliases", source)
            assert observed.count(b"fs:walk-entry") == 4 and b"(fs:end 4) fs:closed" in observed, observed
            assert b'"first/leaf"' in observed and b'"second/leaf"' in observed, observed
            source = prefix + '(= (fs:walk-entry $p $r $n $h $i) (println! forbidden-walk))\n' \
                + f'!(let $owner (fs:walk-open {json.dumps(str(links))}) ' \
                + '(let $one (fs:walk-next $owner no-follow ()) ' \
                + '(let ($head $fields) (decons-atom $one) ' \
                + '(let $closed (fs:close $owner) (InertWalk $head $fields $closed)))))\n'
            observed = run(language, "walk-hostile-constructor", source)
            assert b"InertWalk fs:walk-entry" in observed, observed
        observed = run(language, "directory_entries_positive", path=nested)
        assert observed.count(b"fs:entry") == 2 and b'"first"' in observed and b'"second"' in observed, observed
        assert b"(fs:end 2)" in observed, observed
        if language != "prime":
            observed = run(language, "walk_batch_entries_positive", path=nested)
            assert b"BatchEntries 2 fs:closed" in observed, observed
            observed = run(language, "walk_batch_empty_positive", path=empty)
            assert b"BatchEmpty 0 (fs:end 0) fs:closed" in observed, observed
            observed = run(language, "walk_batch_fault_negative", path=nested)
            assert observed.count(b"BatchFaultKind fs:invalid-handle") == 1, observed
            assert b"BatchStopped -1" in observed and b"fs:end" not in observed, observed
        observed = run(language, "directory_invalid_negative", path=data)
        assert b"fs:failed fs:missing open-directory" in observed, observed
        observed = run(language, "bytes_exact_positive", path=data)
        assert observed.count(b"fs:chunk") == 2 and b"(fs:end 4)" in observed, observed
        observed = run(language, "bytes_zero_positive", path=data)
        assert b'(BytesZero (fs:chunk "" 0) (fs:chunk "a" 0))' in observed, observed
        observed = run(language, "bytes_fault_negative", path=empty)
        assert b"fs:failed fs:io read-chunk" in observed and b"unknown-position" in observed, observed
        observed = run(language, "lifetime_independent_positive", path=data)
        assert observed.count(b'(fs:chunk "a" 0)') == 2 and b"fs:failed" not in observed, observed
        observed = run(language, "lifetime_retained_positive", path=data)
        assert observed.count(b"fs:chunk") == 2 and b"fs:failed" not in observed, observed
        observed = run(language, "lifetime_closed_negative", path=data)
        assert b"fs:failed fs:invalid-handle" in observed, observed
        observed = run(language, "retained_bytes_closed_positive", path=large_data)
        assert b"RetainedBytesClosed 65536 fs:closed" in observed, observed
        observed = run(language, "retained_bytes_space_positive", path=large_data)
        assert b"RetainedBytesSpace 65536" in observed, observed
        observed = run(language, "retained_bytes_closed_negative", path=large_data)
        assert b"RetainedBytesFault 65536" in observed and b"fs:failed fs:invalid-handle" in observed, observed
        observed = run(language, "metadata_regular_positive", path=data)
        assert b"(fs:info regular 4 (fs:identity" in observed, observed
        observed = run(language, "metadata_links_positive", path=link)
        assert b"fs:info symlink" in observed and b"fs:info regular 4" in observed, observed
        os.utime(data, ns=(1_700_000_000_000_000_000, 1_700_000_000_123_456_789))
        observed = run(language, "metadata_modified_positive", path=data)
        assert b"(fs:modified 1700000000 123456789))" in observed, observed
        assert observed.count(b"(fs:info regular 4 (fs:identity") == 2, observed
        os.chmod(data, 0o640)
        observed = run(language, "metadata_permissions_positive", path=link)
        followed, linked = stat.S_IMODE(os.stat(link).st_mode), stat.S_IMODE(os.lstat(link).st_mode)
        assert f"(FollowedAndLink (fs:info regular 4 (fs:identity".encode() in observed, observed
        assert f"(fs:permissions {followed})) (fs:info symlink".encode() in observed, observed
        assert f"(fs:permissions {linked})))".encode() in observed, observed
        os.chmod(data, 0o600)
        assert f"(fs:permissions {0o600})".encode() in run(language, "metadata_permissions_positive", path=data)
        sticky = output / "sticky"
        sticky.mkdir(exist_ok=True)
        os.chmod(sticky, 0o1750)
        assert f"(fs:permissions {0o1750})".encode() in run(language, "metadata_permissions_positive", path=sticky)
        observed = run(language, "metadata_missing_negative", path=output / "absent")
        assert b"fs:failed fs:missing metadata" in observed, observed
        # A native answer must not run host equations that happen to share
        # the data constructor's spelling, including nested fields.
        source = prefix + '(= (fs:chunk $bytes $offset) (println! forbidden-chunk))\n' \
            + '(= (fs:progress $count $position) (println! forbidden-progress))\n' \
            + '(= (fs:end $offset) (println! forbidden-end))\n' \
            + '(= (fs:offset $pos) (println! forbidden-offset))\n' \
            + f'!(let $owner (fs:open-read {json.dumps(str(data))} file) ' \
            + '(let $pos (fs:seek $owner 0 current) ' \
            + '(let $value (fs:read-chunk $owner 1) (let $closed (fs:close $owner) ' \
            + '(function (return (InertPair $pos $value)))))))\n' \
            + f'!(fs:metadata {json.dumps(str(output / "absent"))} follow)\n'
        observed = run(language, "inert-native-data", source)
        assert b"fs:chunk" in observed and b"(fs:offset 0)" in observed and b"forbidden-" not in observed, observed
        # 2-arg (fs:open-read path file) rejects directories via fstat while 1-arg keeps opening them.
        source = prefix + f'!(let $dir1 (fs:open-read {json.dumps(str(empty))}) ' \
            + '(let $synced (fs:sync $dir1) (let $closed (fs:close $dir1) ' \
            + f'(let $dir2 (fs:open-read {json.dumps(str(empty))} file) ' \
            + f'(let $bad (fs:open-read {json.dumps(str(data))} directory) ' \
            + '(OpenReadFilePolicy $synced $closed $dir2 $bad))))))\n'
        observed = run(language, "open-read-file-policy", source)
        assert b"OpenReadFilePolicy fs:synced fs:closed (fs:failed fs:io open-read" in observed, observed
        assert b" 21 (fs:progress 0 known-position)" in observed, observed
        assert b"(fs:failed fs:invalid-argument open-read" in observed, observed
        # (fs:seek owner signed-offset set|current|end): atomic offset/error, alias visibility,
        # independent owners, and closed-handle refusal.
        source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))} file) ' \
            + f'(let $other (fs:open-read {json.dumps(str(data))} file) ' \
            + '(let $alias $owner ' \
            + '(let $c0 (fs:read-chunk $owner 2) ' \
            + '(let $t1 (fs:seek $alias 0 current) ' \
            + '(let $s1 (fs:seek $alias -1 current) ' \
            + '(let $c1 (fs:read-chunk $owner 1) ' \
            + '(let $se (fs:seek $owner -1 end) ' \
            + '(let $c2 (fs:read-chunk $alias 2) ' \
            + '(let $neg (fs:seek $owner -1 set) ' \
            + '(let $badw (fs:seek $owner 0 bogus) ' \
            + '(let $still (fs:seek $alias 0 current) ' \
            + '(let $ind (fs:seek $other 0 current) ' \
            + '(let $cl1 (fs:close $owner) ' \
            + '(let $after (fs:seek $alias 0 set) ' \
            + '(let $cl2 (fs:close $other) ' \
            + '(SeekFlow $t1 $s1 $c1 $se $c2 $neg $badw $still $ind $cl1 $after $cl2)))))))))))))))))\n'
        observed = run(language, "seek-reader-flow", source)
        assert b"(fs:offset 2) (fs:offset 1)" in observed, observed
        assert b'(fs:offset 3) (fs:chunk "z" 3)' in observed, observed
        assert b"(fs:failed fs:io seek" in observed and b" 22 (fs:progress 4 known-position)" in observed, observed
        assert b"(fs:failed fs:invalid-argument seek" in observed, observed
        assert b"(fs:offset 4) (fs:offset 0) fs:closed (fs:failed fs:invalid-handle seek" in observed, observed
        # Alias retained in a space shares seek and read position.
        source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))} file) ' \
            + '(let $_ (add-atom &self (saved-seek-reader $owner)) ' \
            + '(let $s1 (fs:seek $owner 3 set) ' \
            + '(let $c1 (match &self (saved-seek-reader $h) (fs:read-chunk $h 2)) ' \
            + '(let $t1 (fs:seek $owner 0 current) ' \
            + '(let $cl (fs:close $owner) (SpaceAliasSeek $s1 $c1 $t1 $cl)))))))\n'
        observed = run(language, "seek-space-alias", source)
        assert b'(SpaceAliasSeek (fs:offset 3) (fs:chunk "z" 3) (fs:offset 4) fs:closed)' in observed, observed
        source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))}) ' \
            + '(let $invalid (fs:read-chunk $owner -1) ' \
            + '(let $value (fs:read-chunk $owner 1) (let $closed (fs:close $owner) (AfterInvalid $invalid $value)))))\n'
        observed = run(language, "invalid-does-not-consume", source)
        assert b"fs:invalid-argument" in observed and b'(fs:chunk "a" 0)' in observed, observed
        observed = run(language, "entry-directory", prefix + '!(system:entry-directory)\n', cwd=empty)
        assert json.dumps(str(output)).encode() in observed, observed
        expected_entry = str(ROOT / "tests/filesystem_v1")
        observed = run(language, "entry_directory_positive", cwd=empty)
        assert json.dumps(expected_entry).encode() in observed, observed
        observed = run(language, "entry_imports_positive", cwd=empty)
        assert observed.count(json.dumps(expected_entry).encode()) == 2, observed
        observed = run(language, "entry_inline_negative", cwd=empty, inline=True)
        assert b"entry directory is not established" in observed, observed
        # Returning equal answers after the effect does not perform the read
        # twice. The next read starts at byte one.
        source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))}) ' \
            + '(let $first (fs:read-chunk $owner 1) ' \
            + '(let $copies (collapse (superpose ($first $first))) ' \
            + '(let $next (fs:read-chunk $owner 1) ' \
            + '(let $closed (fs:close $owner) (ReadOnce $copies $next))))))\n'
        observed = run(language, "read-once-before-choice", source)
        assert observed.count(b'(fs:chunk "a" 0)') == 2 and b"fs:failed" not in observed, observed
        if language != "prime":
            source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))}) ' \
                + '(let $work (work-new (superpose (1 2))) ' \
                + '(let $bound (work-budget $work 1) (let $paused (work-take $work 1) ' \
                + '(let $unbounded (work-budget $work 0) (let $resumed (work-take $work 3) ' \
                + '(let $value (fs:read-chunk $owner 1) (let $closed (fs:close $owner) ' \
                + '(let $cancelled (work-cancel $work) (PausedRead $paused $resumed $value))))))))))\n'
            observed = run(language, "pause-resume", source)
            assert b"(taken () paused) (taken (1 2) complete)" in observed, observed
            assert b'(fs:chunk "a" 0)' in observed, observed
            assert b"failed" not in observed, observed
            # A paused request must not consume a read ahead of its boundary.
            source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))}) ' \
                + '(let $work (work-new (fs:read-chunk $owner 1)) ' \
                + '(let $bound (work-budget $work 1) (let $paused (work-take $work 1) ' \
                + '(let $value (fs:read-chunk $owner 1) (let $closed (fs:close $owner) ' \
                + '(let $cancelled (work-cancel $work) (PausedBeforeRead $paused $value))))))))\n'
            observed = run(language, "budgeted-read-boundary", source)
            assert b"(taken () paused)" in observed, observed
            assert b'(fs:chunk "a" 0)' in observed, observed
            if language == "petta":
                source = prefix + f'!(let $owner (fs:open-read {json.dumps(str(data))}) ' \
                    + '(let $work (work-new (fs:read-chunk $owner 1)) ' \
                    + '(let $bound (work-budget $work 1) (let $paused (work-take $work 1) ' \
                    + '(let $unbounded (work-budget $work 0) (let $resumed (work-take $work 2) ' \
                    + '(let $next (fs:read-chunk $owner 1) (let $closed (fs:close $owner) ' \
                    + '(let $cancelled (work-cancel $work) (ResumedRead $paused $resumed $next))))))))))\n'
                observed = run(language, "budgeted-read-resume", source)
                assert b"(taken () paused)" in observed and b'(fs:chunk "a" 0)' in observed, observed
                assert b"failed" not in observed and b' 1)' in observed, observed

        # Buffered delimited streaming (fs:read-line / fs:read-until), forged-handle
        # refusal, 10 MiB line, POSIX FIFO pipe, and fs:with-open-read scope cleanup.
        empty_file = output / "stream-empty"
        empty_file.write_bytes(b"")
        lines_file = output / "stream-lines"
        lines_file.write_bytes(b"a\n\n")
        noterm_file = output / "stream-noterm"
        noterm_file.write_bytes(b"a\nb")
        big_file = output / "stream-10mb"
        ten_mb = 10 * 1024 * 1024
        if not big_file.exists() or big_file.stat().st_size != ten_mb + 6:
            big_file.write_bytes(b"A" + (b"x" * (ten_mb - 2)) + b"Z\ntail\n")

        nl = b"\n" if language == "petta" else b"\\n"
        # Empty file vs empty last line vs EOF + no final newline.
        source = prefix + (
            f'!(let $o1 (fs:open-read {json.dumps(str(empty_file))}) '
            '(let $e1 (fs:read-line $o1 64) (let $c1 (fs:close $o1) (EmptyLine $e1 $c1))))\n'
            f'!(let $o2 (fs:open-read {json.dumps(str(lines_file))}) '
            '(let $r1 (fs:read-line $o2 64) (let $r2 (fs:read-line $o2 64) '
            '(let $e2 (fs:read-line $o2 64) (let $c2 (fs:close $o2) (EmptyLast $r1 $r2 $e2 $c2))))))\n'
            f'!(let $o3 (fs:open-read {json.dumps(str(noterm_file))}) '
            '(let $n1 (fs:read-line $o3 64) (let $n2 (fs:read-line $o3 64) '
            '(let $e3 (fs:read-line $o3 64) (let $c3 (fs:close $o3) (NoTerm $n1 $n2 $e3 $c3))))))\n'
        )
        observed = run(language, "stream-lines-basic", source)
        assert b"(EmptyLine (fs:end 0) fs:closed)" in observed, observed
        assert (b'(EmptyLast (fs:record "a' + nl + b'" 0) (fs:record "' + nl + b'" 2) (fs:end 3) fs:closed)') in observed, observed
        assert (b'(NoTerm (fs:record "a' + nl + b'" 0) (fs:record "b" 2) (fs:end 3) fs:closed)') in observed, observed

        # 10 MiB line read whole + refused by name at 1 byte short + sticky fault.
        source = prefix + "!(import! &self str)\n" + (
            f'!(let $o (fs:open-read {json.dumps(str(big_file))}) '
            f'(case (fs:read-line $o {ten_mb + 1}) '
            '(((fs:record $bytes $off) '
            '(let $len (str:byte-length $bytes) '
            '(let $next (fs:read-line $o 64) '
            '(let $end (fs:read-line $o 64) '
            '(let $c (fs:close $o) (BigLine $len $off $next $end $c))))))))) \n'
            f'!(let $o2 (fs:open-read {json.dumps(str(big_file))}) '
            f'(let $f1 (fs:read-line $o2 {ten_mb}) '
            '(let $f2 (fs:read-line $o2 64) '
            '(let $c2 (fs:close $o2) (BigLimit $f1 $f2 $c2)))))\n'
        )
        observed = run(language, "stream-10mb-line", source)
        assert (f'(BigLine {ten_mb + 1} 0 (fs:record "tail'.encode() + nl +
                f'" {ten_mb + 1}) (fs:end {ten_mb + 6}) fs:closed)'.encode()) in observed, observed
        assert observed.count(b"fs:failed fs:limit-exceeded read-until") == 2, observed

        # Forged NativeHandle rejected while a genuine handle is live; hostile fs:record stays inert.
        source = prefix + (
            '(= (fs:record $bytes $off) (println! forbidden-record))\n'
            f'!(let $o (fs:open-read {json.dumps(str(lines_file))}) '
            '(let $forged (fs:read-line (NativeHandle "file-reader" 1) 64) '
            '(let $real (fs:read-line $o 64) '
            '(let $c (fs:close $o) (function (return (ForgedCheck $forged $real $c)))))))\n'
        )
        observed = run(language, "stream-forged-and-inert", source)
        assert b"fs:failed fs:invalid-handle read-until" in observed, observed
        assert (b'(fs:record "a' + nl + b'" 0)') in observed, observed

        # POSIX FIFO pipe with trickled writes from a writer thread.
        fifo = output / f"{language}-stream.fifo"
        if fifo.exists():
            fifo.unlink()
        os.mkfifo(fifo, 0o600)
        writer_errors = []
        def write_fifo():
            try:
                with open(fifo, "wb", buffering=0) as fh:
                    for piece in (b"pi", b"pe\n", b"\n", b"en", b"d"):
                        fh.write(piece)
                        time.sleep(0.005)
            except Exception as exc:
                writer_errors.append(exc)
        t = threading.Thread(target=write_fifo, daemon=True)
        t.start()
        try:
            source = prefix + (
                f'!(let $o (fs:open-read {json.dumps(str(fifo))}) '
                '(let $a (fs:read-line $o 64) (let $b (fs:read-line $o 64) '
                '(let $c (fs:read-line $o 64) (let $d (fs:read-line $o 64) '
                '(let $cl (fs:close $o) (PipeRead $a $b $c $d $cl)))))))\n'
            )
            observed = run(language, "stream-fifo-pipe", source)
        finally:
            t.join(timeout=10)
            if fifo.exists():
                fifo.unlink()
        assert not writer_errors, writer_errors
        assert (b'(PipeRead (fs:record "pipe' + nl + b'" 0) (fs:record "' + nl + b'" 5) '
                b'(fs:record "end" 6) (fs:end 9) fs:closed)') in observed, observed

        # Scoped bracket fs:with-open-read: normal return closes escaped handle,
        # missing-file returns fs:failed without calling body, empty/multi-answer
        # and returned Error all close handle deterministically.
        if language != "prime":
            source = prefix + (
                '(= (scoped:must-not-run $owner) (println! forbidden-open))\n'
                '(= (scoped:save-and-read $owner) '
                '(let $_ (add-atom &self (SavedOk $owner)) (fs:read-line $owner 64)))\n'
                '(= (scoped:save-and-empty $owner) '
                '(let $_ (add-atom &self (SavedEmpty $owner)) (empty)))\n'
                '(= (scoped:save-and-multi $owner) '
                '(let $_ (add-atom &self (SavedMulti $owner)) '
                '(superpose ((fs:read-line $owner 64) (fs:read-line $owner 64)))))\n'
                '(= (scoped:save-and-error-val $owner) '
                '(let $_ (add-atom &self (SavedErr $owner)) (Error scoped-val "data")))\n'
                f'!(let $ok (fs:with-open-read {json.dumps(str(lines_file))} scoped:save-and-read) '
                '(let $after (match &self (SavedOk $h) (fs:read-line $h 64)) '
                '(ScopedOk $ok $after)))\n'
                f'!(fs:with-open-read {json.dumps(str(output / "absent-scoped"))} scoped:must-not-run)\n'
                f'!(let $em (collapse (fs:with-open-read {json.dumps(str(lines_file))} scoped:save-and-empty)) '
                '(let $after (match &self (SavedEmpty $h) (fs:read-line $h 64)) '
                '(ScopedEmpty $em $after)))\n'
                f'!(let $mu (collapse (fs:with-open-read {json.dumps(str(lines_file))} scoped:save-and-multi)) '
                '(let $after (match &self (SavedMulti $h) (fs:read-line $h 64)) '
                '(ScopedMulti $mu $after)))\n'
                f'!(case (fs:with-open-read {json.dumps(str(lines_file))} scoped:save-and-error-val) '
                '(((Error $src $msg) (let $after (match &self (SavedErr $h) (fs:read-line $h 64)) '
                '(ScopedErrVal $src $msg $after)))))\n'
            )
            observed = run(language, "with-open-read-scopes", source)
            assert (b'(ScopedOk (fs:record "a' + nl + b'" 0) (fs:failed fs:invalid-handle read-until') in observed, observed
            assert b"fs:failed fs:missing open-read" in observed, observed
            assert b"(ScopedEmpty () (fs:failed fs:invalid-handle read-until" in observed, observed
            assert (b'(ScopedMulti ((fs:record "a' + nl + b'" 0) (fs:record "' + nl + b'" 2)) (fs:failed fs:invalid-handle read-until') in observed, observed
            assert b'(ScopedErrVal scoped-val "data" (fs:failed fs:invalid-handle read-until' in observed, observed

        # PeTTa raised exception inside fs:with-open-read: propagates to outer catch
        # AND closes the handle deterministically before unwinding!
        if language == "petta":
            source = prefix + (
                '(= (scoped:save-and-raise $owner) '
                '(let $_ (add-atom &self (SavedRaise $owner)) '
                '(let $_2 (fs:read-line $owner 64) (/ 1 0))))\n'
                f'!(let $caught (catch (fs:with-open-read {json.dumps(str(lines_file))} scoped:save-and-raise)) '
                '(let $after (match &self (SavedRaise $h) (fs:read-line $h 64)) '
                '(ScopedRaised $caught $after)))\n'
            )
            observed = run(language, "with-open-read-petta-raise", source)
            assert b"(ScopedRaised (Error" in observed, observed
            assert b"(fs:failed fs:invalid-handle read-until" in observed, observed
            # Lambda callable form in PeTTa.
            source = prefix + (
                f'!(fs:with-open-read {json.dumps(str(lines_file))} '
                '(|-> ($h) (let $a (fs:read-line $h 64) (let $b (fs:read-line $h 64) (LamRead $a $b)))))\n'
            )
            observed = run(language, "with-open-read-petta-lambda", source)
            assert (b'(LamRead (fs:record "a' + nl + b'" 0) (fs:record "' + nl + b'" 2))') in observed, observed
        # Reading line by line keeps no memory of the lines it has read,
        # wherever the loop stands.
        if language != "prime":
            loops = (
                '(= (lines:count $owner $n) (case (fs:read-line $owner 1000) '
                '(((fs:record $bytes $at) (lines:count $owner (+ $n 1))) '
                '((fs:end $at) $n) ($other $other))))\n'
                '(= (lines:all $owner) (lines:count $owner 0))\n'
                '!(let $o (fs:open-read "{path}") (let $n (lines:count $o 0) (Opened $n)))\n'
                '!(let $n (fs:with-open-read "{path}" lines:all) (Held $n))\n'
                '!(let $o (fs:open-read "{path}") '
                '(Compared (== {lines} (case (fs:read-line $o 1000) '
                '(((fs:record $bytes $at) (lines:count $o 1)))))))\n')
            peaks = []
            for lines in (2000, 32000):
                path = output / f"lines-{lines}"
                path.write_text("".join(f"line {i}\n" for i in range(lines)), encoding="utf-8")
                script = output / f"{language}-lines-{lines}.metta"
                script.write_text(prefix + loops.replace("{path}", str(path)).replace("{lines}", str(lines)),
                                  encoding="utf-8")
                answers = output / f"{language}-lines-{lines}.stdout"
                with open(answers, "wb") as out:
                    child = subprocess.Popen([str(binary), "--lang", language, str(script)], cwd=ROOT,
                                             stdout=out, stderr=subprocess.STDOUT)
                    _, status, usage = os.wait4(child.pid, 0)
                    child.returncode = os.waitstatus_to_exitcode(status)
                observed = answers.read_bytes()
                true = b"true" if language == "petta" else b"True"
                for answer in (b"(Opened %d)" % lines, b"(Held %d)" % lines, b"(Compared %s)" % true):
                    assert child.returncode == 0 and answer in observed, (child.returncode, observed)
                peaks.append(usage.ru_maxrss)
                path.unlink()
                count += 1
            assert peaks[1] < peaks[0] + 16 * 1024, ("memory grows with the lines read (KiB)", peaks)
    if (output / "stream-10mb").exists():
        (output / "stream-10mb").unlink()
    print(f"(FilesystemV1Summary {count} 0)")


if __name__ == "__main__":
    main()
