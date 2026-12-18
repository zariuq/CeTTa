"""An explicitly installed, content-addressed Metamath service for Relay.

The caller supplies the mm-lean4 executable and grants *bytes*, not
filenames. Includes are disabled. The verifier's output is evidence from
a selected host service; the adapter is not another proof kernel.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from . import Callback, Symbol


def interpret_return(code, stdout, stderr):
    if stderr:
        return Symbol("Unavailable")
    if code == 0:
        complete = re.fullmatch(r"verified, ([0-9]+) objects\n?", stdout)
        if complete:
            return (Symbol("Verified"), int(complete[1]))
        partial = re.fullmatch(r"accepted, ([0-9]+) objects, ([0-9]+) incomplete proof\(s\): .*\n?",
                               stdout)
        if partial and int(partial[2]) > 0:
            return (Symbol("Incomplete"), int(partial[1]), int(partial[2]))
    if code == 1:
        bad = re.match(r"at [0-9]+:[0-9]+: \[code #([0-9]+)\] .*?\[tag ([^\]]+)\]", stdout)
        if bad:
            # Unsupported dependency reads and resource failures are not
            # refutations of the referenced proof.
            if any(word in bad[2].lower() for word in ("include", "file", "resource", "limit")):
                return Symbol("Unavailable")
            return (Symbol("Rejected"), int(bad[1]))
    return Symbol("Unavailable")


class Metamath:
    """One named mm-lean4 instance over the documents provided by the host."""

    def __init__(self, engine, executable, name="host:metamath", timeout=None):
        self.binary = Path(executable).resolve(strict=True)
        self.identity = "mm-lean4:zar:no-includes:" + sha256(self.binary.read_bytes()).hexdigest()
        self.timeout = timeout
        self.documents = {}
        self.invocations = 0
        engine.import_("relay_metamath")
        self.handle = engine.register_callback(name, Callback(self._check, 1))

    def grant(self, data):
        data = bytes(data)
        key = sha256(data).hexdigest()
        self.documents[key] = data
        return key

    def withdraw(self, key):
        self.documents.pop(key, None)

    def _check(self, key):
        data = self.documents.get(key) if isinstance(key, str) else None
        if data is None or sha256(data).hexdigest() != key:
            return Symbol("Unavailable")
        try:
            if not self.identity.endswith(":" + sha256(self.binary.read_bytes()).hexdigest()):
                return Symbol("Unavailable")
            with tempfile.NamedTemporaryFile(suffix=".mm") as source:
                source.write(data)
                source.flush()
                self.invocations += 1
                result = subprocess.run(
                    [str(self.binary), "--mode=zar", "--max-include-resolutions=0",
                     "--show-error-code", source.name],
                    capture_output=True, text=True, timeout=self.timeout)
        except (OSError, UnicodeError, subprocess.TimeoutExpired):
            return Symbol("Unavailable")
        verdict = interpret_return(result.returncode, result.stdout, result.stderr)
        return (Symbol("CheckedBy"), self.identity, key, verdict)

    def verify(self, engine, key):
        return engine.call("mm:verified", self.handle, self.identity, key)
