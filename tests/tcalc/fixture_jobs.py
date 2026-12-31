"""Use the slots assigned to this fixture when running under the suite."""
import os


def fixture_jobs(default):
    slots = os.environ.get("CETTA_SUITE_FIXTURE_JOBS")
    return min(default, int(slots)) if slots else default
