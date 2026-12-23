"""Local owner adapter between the PeTTa KB and the Relay reader.

Only closed, first-order packet syntax crosses this text port. Use the
native Relay interface for terms with binders. The owner chooses the
reader, the directory, and the request to check independently of a packet.
"""
from pathlib import Path
import re
import subprocess

if __package__:
    from .space_service_client import E, S, Symbol, MAX_BYTES
    from .value_worker_client import Worker
else:
    from space_service_client import E, S, Symbol, MAX_BYTES
    from value_worker_client import Worker

ROOT = Path(__file__).resolve().parents[1]


def ground(value):
    """Render a closed symbol tree using the shared reader fragment."""
    if isinstance(value, tuple):
        return "(" + " ".join(map(ground, value)) + ")"
    if type(value) is int and 0 <= value < 2**63:
        return str(value)
    if isinstance(value, Symbol) and isinstance(value.name, str):
        if re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]*", value.name):
            return value.name
    raise ValueError("outside the ground packet syntax")


def recheck(binary, request, packet, timeout=30):
    """Replay the article, ignoring any historical verdict."""
    code = (
        "!(import! &self relay_refinement)\n"
        f"!(case (refine:receive (quote {ground(request)}) (quote {ground(packet)})) "
        "(((Established $goal $evidence $support) Established) ($other Refused)))\n"
    )
    result = subprocess.run(
        [str(Path(binary).resolve()), "--quiet", "--lang", "relay", "-e", code],
        cwd=ROOT, timeout=timeout, capture_output=True, text=True, check=True,
    )
    return result.stdout.strip() == "[Established]"


class Workspace:
    """A local writer with immutable contribution and revision identities."""

    def __init__(self, binary, worker, directory, byte_budget=MAX_BYTES):
        self.binary = Path(binary).resolve()
        self.directory = str(Path(directory).resolve(strict=True))
        self.byte_budget = byte_budget
        self.owner = Worker(Path(worker).resolve(), ROOT / "lib/petta/relay_proofs.metta",
                            "proofkb:run", language="petta", import_mode="relative")

    def close(self):
        self.owner.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def _call(self, op, *args):
        return self.owner.call(E("At", self.directory, E(op, *args), self.byte_budget))

    def invite(self, key, request):
        ground(request)
        return self._call("Invite", key, request)

    def propose(self, key, identity, draft):
        ground(draft)
        return self._call("Propose", key, identity, draft)

    def withdraw(self, key):
        return self._call("Withdraw", key)

    def inspect(self, key, ids):
        return self._call("Inspect", key, tuple(ids))

    def publish(self, key, ids, revision, request, packet):
        if not recheck(self.binary, request, packet):
            return S("Refused")
        return self._call("Publish", key, tuple(ids), revision, packet)

    def resolve(self, key, ids, revision, packet):
        """Recover the previous operation after a lost response."""
        return self._call("Resolve", key, tuple(ids), revision, packet)

    def history(self, key, revision):
        """Read historical evidence. This grants no current permission."""
        return self._call("History", key, revision)
