"""Schedule the PeTTa comparisons without changing their result order."""
from concurrent.futures import ThreadPoolExecutor
import os


def comparisons(programs, compare):
    # The rational-tree fixture can occupy a worker for the whole timeout
    # without the optional Prolog library. Start it early so its tail does
    # not delay the rest of the corpus. Every occurrence has its own future.
    workers = int(os.environ.get("CETTA_SUITE_FIXTURE_JOBS", "2"))
    order = sorted(range(len(programs)),
                   key=lambda i: os.path.basename(programs[i]) != "rational_terms.metta")
    with ThreadPoolExecutor(workers) as pool:
        pending = {i: pool.submit(compare, programs[i]) for i in order}
        for i in range(len(programs)):
            yield pending[i].result()
