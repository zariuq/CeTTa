"""An explicitly installed comparison service over scoped Relay syntax.

A request is a batch of closed comparison articles. The callback sends
only the submitted values to the selected host process. There is no
shell command or path in the object language. The host chooses the
checker and identifies it; a receipt is data, not a proof capability.
"""
from hashlib import sha256
import json
import subprocess

from . import Callback, Symbol


# The checkers have their own declarations of lists and of occurrences in a list.
# In Relay these belong to the modules lists and occurs. A program can declare the
# same words itself, so each pair of spellings changes places: distinct names
# remain distinct in a request.
_DECLARED = {f"{module}::{word}": word
             for module, words in (("lists", ("List", "nil", "cons")),
                                   ("occurs", ("Occurs", "first-at", "past-one")))
             for word in words}
_DECLARED |= {word: name for name, word in _DECLARED.items()}


def _name(x):
    return _DECLARED.get(x.name, x.name)


def _wire(x, *, signed=False):
    if isinstance(x, Symbol):
        return _name(x)
    if type(x) is bool or (type(x) is int and (signed or x >= 0)):
        return x
    if isinstance(x, tuple):
        return [_wire(t, signed=signed) for t in x]
    raise ValueError("outside scoped mathematical syntax")


def _same_syntax(left, right):
    """Equality on validated articles. A Boolean is not a level or index."""
    if left is right:
        return True
    if type(left) is not type(right):
        return False
    if isinstance(left, tuple):
        return len(left) == len(right) and all(
            _same_syntax(x, y) for x, y in zip(left, right)
        )
    return left == right


class _Review:
    """Transport a batch under one host-selected reading of its results."""

    def __init__(self, engine, command, authority, *, cwd=None, timeout=None, name=None):
        if isinstance(command, (str, bytes)) or not command:
            raise ValueError("checker command must be an argument sequence")
        if not isinstance(authority, str) or not authority:
            raise ValueError("name the selected authority")
        self.command = tuple(command)
        self.authority = authority
        self.cwd = cwd
        self.timeout = timeout
        self.enabled = True
        self.invocations = 0
        engine.import_("conversion")
        self.handle = engine.register_callback(self.default_name if name is None else name, Callback(self._check, 1))

    def withdraw(self):
        self.enabled = False

    def _line(self, article):
        return json.dumps(_wire(article), ensure_ascii=True, separators=(",", ":"))

    def _input(self, batch, lines):
        return "\n".join(lines) + "\n"

    def _accept(self, article, verdict):
        return verdict in self.verdicts

    def _check(self, batch):
        if not self.enabled or not isinstance(batch, tuple):
            return Symbol("Unavailable")
        lines = []
        for article in batch:
            try:
                line = self._line(article)
            except (ValueError, RecursionError):
                line = "null"
            lines.append(line)
        if not lines:
            return (Symbol("Compared"), self.authority, ())
        try:
            self.invocations += 1
            reply = subprocess.run(self.command, cwd=self.cwd, text=True, capture_output=True,
                                   input=self._input(batch, lines), timeout=self.timeout)
        except (OSError, UnicodeError, RecursionError, subprocess.TimeoutExpired):
            return Symbol("Unavailable")
        results = reply.stdout.splitlines()
        if (reply.returncode or reply.stderr or len(results) != len(lines)
                or not all(self._accept(a, s) for a, s in zip(batch, results))):
            return Symbol("Unavailable")
        entries = tuple((Symbol("Receipt"), sha256(line.encode("ascii")).hexdigest(), Symbol(s))
                        if line != "null" else Symbol("Outside")
                        for line, s in zip(lines, results))
        return (Symbol("Compared"), self.authority, entries)

    def verify(self, engine, articles):
        return engine.call("conversion:audit", self.handle, self.authority, tuple(articles))

class Conversion(_Review):
    """Compare typed terms in the supported universe tower."""
    default_name = "host:conversion"
    verdicts = ("Established", "Unresolved", "Outside")


class Induction(_Review):
    """Replay the structural paths of a printed family, not type formation."""
    default_name = "host:induction"
    verdicts = ("Established", "Rejected", "Outside")


class IntegerRegion(_Review):
    """Compare scoped integer definitions with a register region, including calls."""
    default_name = "host:integer-region"
    verdicts = ("Established", "Rejected", "Outside")

    def _line(self, article):
        return json.dumps(_wire(article, signed=True), ensure_ascii=True, separators=(",", ":"))


class EquationPlan(_Review):
    """Validate a register plan against scoped recursive equations.

    The review subject is a plan, not an executable memory image or
    permission to replace any live definition.
    """
    default_name = "host:equation-plan"
    verdicts = ("Established", "Rejected", "Outside")


def linked_payload(batch, lines):
    """Factor one identical scoped document, never a partial or inferred match."""
    if len(batch) < 2 or not all(
        line != "null" and len(a) == 5 and _same_syntax(a[1], batch[0][1])
        for a, line in zip(batch, lines)
    ):
        return "\n".join(lines) + "\n"
    packet = (Symbol("LinkedPlans"), batch[0][1], *(a[2:] for a in batch))
    return json.dumps(_wire(packet), ensure_ascii=True, separators=(",", ":")) + "\n"


class LinkedPlan(_Review):
    """Check all-depth numerical agreement, not a proof or a permission."""
    default_name = "host:linked-plan"
    verdicts = ("Established", "Rejected", "Unresolved", "Outside")

    def _line(self, article):
        if not isinstance(article, tuple) or article[:1] != (Symbol("LinkedPlan"),):
            return "null"
        return super()._line(article)

    def _input(self, batch, lines):
        return linked_payload(batch, lines)


def contract_payload(batch, lines):
    """Factor exactly the shared proof, fixed input and requested family."""
    if len(batch) < 2 or not all(
        line != "null" and isinstance(a, tuple) and len(a) == 7 and
        a[0] == Symbol("EquationContract") and _same_syntax(a[4:], batch[0][4:])
        for a, line in zip(batch, lines)
    ):
        return "\n".join(lines) + "\n"
    choices = ((Symbol("Candidate"), *a[1:4]) for a in batch)
    packet = (Symbol("EquationContracts"), *batch[0][4:], *choices)
    return json.dumps(_wire(packet), ensure_ascii=True, separators=(",", ":")) + "\n"


class EquationContract(_Review):
    """Check a retained method and a postcondition on the replacement.

    The receiver replays both kernel readings against the declaration
    reconstructed from the same replacement equations.
    """
    default_name = "host:equation-contract"
    verdicts = ("ContractTranslated", "Incompatible", "Unresolved", "Outside")

    def _line(self, article):
        if not isinstance(article, tuple) or article[:1] != (Symbol("EquationContract"),):
            return "null"
        return super()._line(article)

    def _input(self, batch, lines):
        return contract_payload(batch, lines)


class Staging(_Review):
    """Review the actual assembled source and its dependent result type."""
    default_name = "host:staging"
    verdicts = ("Established", "ChangedSource", "Unresolved", "Outside")


def _article_wire(x):
    """Keep source symbols apart from string-valued constructor labels."""
    if isinstance(x, Symbol):
        return {"symbol": _name(x)}
    if type(x) is str or type(x) is bool or (type(x) is int and x >= 0):
        return x
    if isinstance(x, tuple):
        return [_article_wire(t) for t in x]
    raise ValueError("outside scoped inference syntax")


class ConstructorReview(_Review):
    """Replay named constructor readings against the receiving signature."""
    default_name = "host:constructors"
    verdicts = ("Unresolved", "Outside", "IndexLimit", "ExpansionLimit", "ExposureLimit")

    @staticmethod
    def _kind(article):
        if isinstance(article, tuple):
            if len(article) == 4 and article[0] in (Symbol("Constructor"), Symbol("Catalogue")):
                return article[0].name
            if (len(article) == 5 and article[0] == Symbol("Occurrence")
                    and type(article[2]) is int and article[2] >= 0):
                return "Occurrence"
            if len(article) == 3 and article[0] == Symbol("Opening"):
                return "Opening"
        return None

    def _line(self, article):
        if self._kind(article) is None:
            return "null"
        return json.dumps(_article_wire(article), ensure_ascii=True, separators=(",", ":"))

    def _accept(self, article, verdict):
        if verdict in ("ConstructorChecked", "CatalogueChecked", "OccurrenceChecked"):
            return self._kind(article) == verdict.removesuffix("Checked")
        if verdict in ("LayerChecked", "DifferentResidual"):
            return self._kind(article) == "Opening"
        return super()._accept(article, verdict)


class Formation(_Review):
    """Review declarations and clients in order over the natural-number basis."""
    default_name = "host:formation"
    verdicts = ("Formed", "Checked", "Abstracted", "Interpreted", "Computes", "Agrees", "ExpansionLimit",
                "MaterialFamily", "MaterialMember", "WitnessMismatch", "IndexLimit",
                "BadShape", "TooLarge", "Conflict",
                "UnknownName", "Unresolved", "Outside")

    def _accept(self, article, verdict):
        kind = article[:1] if isinstance(article, tuple) else ()
        limits = ("BadShape", "TooLarge", "Conflict", "UnknownName",
                  "Unresolved", "ExpansionLimit", "Outside")
        members = ("MaterialMember", "WitnessMismatch", "IndexLimit")
        if kind == (Symbol("MaterialMember"),) or verdict in members:
            return kind == (Symbol("MaterialMember"),) and verdict in members + limits
        if kind == (Symbol("MaterialFamily"),) or verdict == "MaterialFamily":
            return kind == (Symbol("MaterialFamily"),) and verdict in ("MaterialFamily",) + limits
        return super()._accept(article, verdict)


def kernel_payload(batch, lines):
    """Factor an identical ordered prefix. Receipt digests still cover each full article."""
    modes = {Symbol("Kernel"): Symbol("KernelBranches"),
             Symbol("KernelLift"): Symbol("KernelLiftBranches")}
    if len(batch) < 2 or not all(
        line != "null" and isinstance(a, tuple) and len(a) >= 3 and a[0] in modes and a[0] == batch[0][0]
        and isinstance(a[1], tuple) and a[1][:1] == (Symbol("Declarations"),)
        for a, line in zip(batch, lines)
    ):
        return "\n".join(lines) + "\n"
    n = 0
    for row in zip(*(a[1] for a in batch)):
        if not all(_same_syntax(x, row[0]) for x in row[1:]):
            break
        n += 1
    if n < 2:
        return "\n".join(lines) + "\n"
    branches = ((Symbol("Branch"), (Symbol("Declarations"), *a[1][n:]), *a[2:]) for a in batch)
    packet = (modes[batch[0][0]], batch[0][1][:n], *branches)
    return json.dumps(_wire(packet), ensure_ascii=True, separators=(",", ":")) + "\n"


class KernelReview(_Review):
    """Submit closed Relay terms to the host's independent typed translation.

    Kernel checks the direct representation; KernelLift may insert checked
    universe lifts. Neither receipt grants authority or is a source verdict.
    """
    default_name = "host:relay-kernel"
    verdicts = ("KernelTranslated", "LiftTranslated", "Unresolved", "Outside")

    def _line(self, article):
        if not isinstance(article, tuple) or article[:1] not in (
                (Symbol("Kernel"),), (Symbol("KernelLift"),)):
            return "null"
        return super()._line(article)

    def _input(self, batch, lines):
        return kernel_payload(batch, lines)

    def _accept(self, article, verdict):
        if verdict in ("Unresolved", "Outside"):
            return True
        if not isinstance(article, tuple) or not article:
            return False
        return ((article[0] == Symbol("Kernel") and verdict == "KernelTranslated") or
                (article[0] == Symbol("KernelLift") and verdict == "LiftTranslated"))

    def install_display(self, engine, name="host:relay-display"):
        """Install optional readout of checked target syntax, not a verdict channel."""
        return engine.register_callback(name, Callback(self.display, 1))

    def display(self, article):
        """Show target types and bodies for a single article after replay."""
        if not self.enabled:
            return Symbol("Unavailable")
        try:
            wire = self._line(article)
            if wire == "null":
                return Symbol("Outside")
            reply = subprocess.run([*self.command, "--display"], cwd=self.cwd, text=True,
                                   input=wire + "\n", capture_output=True, timeout=self.timeout)
            if reply.returncode or reply.stderr:
                return Symbol("Unavailable")
            value = json.loads(reply.stdout)
        except (OSError, ValueError, UnicodeError, RecursionError, subprocess.TimeoutExpired):
            return Symbol("Unavailable")
        if value is None:
            return Symbol("Unresolved")
        if not (isinstance(value, list) and len(value) == 2 and
                all(isinstance(group, list) for group in value)):
            return Symbol("Unavailable")
        for group in value:
            for row in group:
                if not (isinstance(row, list) and len(row) == 3 and
                        isinstance(row[0], str) and isinstance(row[1], str) and
                        (row[2] is None or isinstance(row[2], str))):
                    return Symbol("Unavailable")
        declarations, claims = value
        return (Symbol("Display"), self.authority, article[0],
                tuple(tuple(t for t in entry if t is not None) for entry in declarations),
                tuple(tuple(entry) for entry in claims))
