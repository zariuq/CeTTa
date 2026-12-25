"""Verify ReadOnlySpace refusal on all mutation paths of a read-only source space."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

binary = str(Path(sys.argv[1]).resolve())
imports = "!(import! &self (library store))\n!(import! &self (library lib_he))\n"

writer = """!(let* (((StoreOpened $o) (store:open "STORE_PATH" "create"))
        ((StoreSnapshot $v $e $r) (store:snapshot $o))
        ((StoreEncoded $a) (store:encode (edge alice bob)))
        ((StoreEncoded $m) (store:encode (StoreSpaceV1 "facts/" 1)))
        ((StoreSnapshot $w $ee $rr) (store:commit $o $v
          (ops (put "facts/a" $a) (put "metadata" $m)))))
  (progn
    (store:close $w)
    (store:close $v)
    (store:close $o)))
"""

reader = """!(let* (((StoreOpened $o) (store:open "STORE_PATH" "existing"))
        ((StoreSnapshot $v $e $r) (store:snapshot $o))
        ((StoreSpace $s $se $sr) (store:space-view $v "metadata"))
        ($_ (store:close $v))
        ($_ (store:close $o))
        ($r1 (catch (add-atom $s (edge alice carol))))
        ($r2 (catch (remove-atom $s (edge alice bob))))
        ($r3 (catch (metta (add-atom $s (edge alice carol)) %Undefined% &self)))
        ($r4 (catch (metta (remove-atom $s (edge alice bob)) %Undefined% &self))))
  (progn
    (println! (ADD_DIRECT $r1))
    (println! (REM_DIRECT $r2))
    (println! (ADD_METTA $r3))
    (println! (REM_METTA $r4))))
"""

with tempfile.TemporaryDirectory(prefix="cetta-readonly-source-", dir=os.environ.get("TMPDIR")) as folder:
    root = Path(folder)
    (root / "store").mkdir(mode=0o700)
    store_path = str(root / "store")
    w_path = root / "write.metta"
    w_path.write_text(imports + writer.replace("STORE_PATH", store_path))
    r_path = root / "read.metta"
    r_path.write_text(imports + reader.replace("STORE_PATH", store_path))

    res_w = subprocess.run(
        [binary, "--lang", "petta", str(w_path)],
        stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30,
    )
    assert res_w.returncode == 0, (res_w.returncode, res_w.stdout, res_w.stderr)

    res_r = subprocess.run(
        [binary, "--lang", "petta", str(r_path)],
        stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=30,
    )
    assert res_r.returncode == 0, (res_r.returncode, res_r.stdout, res_r.stderr)
    lines = [l.strip() for l in res_r.stdout.splitlines() if l.strip()]
    for tag in ("ADD_DIRECT", "REM_DIRECT", "ADD_METTA", "REM_METTA"):
        matched = [l for l in lines if l.startswith(f"({tag} ")]
        assert len(matched) == 1, f"missing {tag} in {lines}"
        assert "ReadOnlySpace)" in matched[0], f"{tag} did not return ReadOnlySpace: {matched[0]}"
    print("READONLY_SOURCE_SPACE_OK")
