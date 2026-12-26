"""Run independent comparisons with one explicit grant of parallelism.

An invocation already owns one turn. Extra turns must be requested by
the caller. At most that many cases can be outstanding, including the
one whose result is being examined or reduced to a smaller example.
"""
from argparse import ArgumentTypeError
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from itertools import islice


def add_jobs(parser):
    def positive(text):
        n = int(text)
        if n < 1:
            raise ArgumentTypeError("expected a positive number of jobs")
        return n

    parser.add_argument("--jobs", type=positive, default=1,
                        help="maximum concurrent cases for this invocation (default 1)")


def ordered_cases(worker, cases, jobs):
    """Preserve input order and pull only as much work as we can admit."""
    if jobs == 1:
        yield from map(worker, cases)
        return
    cases = iter(cases)
    with ThreadPoolExecutor(jobs) as pool:
        pending = deque(pool.submit(worker, case) for case in islice(cases, jobs))
        while pending:
            yield pending.popleft().result()
            for case in cases:
                pending.append(pool.submit(worker, case))
                break
