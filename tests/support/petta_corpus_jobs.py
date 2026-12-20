"""Schedule the PeTTa comparisons without changing their result order."""
from concurrent.futures import ThreadPoolExecutor
import os


def needs_absent_prolog(program):
    """Whether PROGRAM needs the optional Prolog library and this build lacks
    it.  A program that sets a flag through the library then has a worker per
    processor in its hyperpose, not the one the flag asks for, and answers
    differently from run to run.  A Prolog-imported rational-term program
    keeps unbound what Prolog would bind, and one of them then sizes an
    unbound list, which enumerates lists of every length as length/2 does,
    growing by hundreds of megabytes a second until its timeout.  The
    programs' own gates skip them the same way."""
    if os.environ.get("CETTA_LIB_PROLOG_ENABLED", "1") == "1":
        return False
    if os.path.basename(program).startswith("rational_terms"):
        return True
    with open(program) as handle:
        return "set_prolog_flag" in handle.read()


def comparisons(programs, compare):
    # The rational-tree fixture is the slowest. Start it early so its tail
    # does not delay the rest of the corpus. Every occurrence has its own
    # future.
    workers = int(os.environ.get("CETTA_SUITE_FIXTURE_JOBS", "2"))
    order = sorted(range(len(programs)),
                   key=lambda i: os.path.basename(programs[i]) != "rational_terms.metta")
    with ThreadPoolExecutor(workers) as pool:
        pending = {i: pool.submit(compare, programs[i]) for i in order}
        for i in range(len(programs)):
            yield pending[i].result()
