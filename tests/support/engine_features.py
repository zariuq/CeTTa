"""What the engine under test was built with.  Prime (ENABLE_LANG_PRIME=1) and the
HTTP provider (ENABLE_HTTP=1) are optional: a test asks the engine, and leaves
out the languages and requests that its build does not have."""
import functools
import subprocess


@functools.cache
def prime_built(engine):
    """Whether ENGINE has Prime: one without it says so when asked for it."""
    asked = subprocess.run([str(engine), "--lang", "prime", "-e", "!(+ 1 2)"],
                           capture_output=True, timeout=60)
    return b"Prime is not built into this binary" not in asked.stderr


def languages(engine, names=("petta", "he", "prime")):
    """NAMES in their order, Prime only if ENGINE has it."""
    return tuple(name for name in names if name != "prime" or prime_built(engine))


@functools.cache
def io_providers(engine):
    """The names that (io:capabilities) lists: proc, timer, http, ws, tcp and others."""
    asked = subprocess.run([str(engine), "--lang", "he", "-e", "!(import! &self io)",
                            "-e", "!(println! (io:capabilities))"],
                           capture_output=True, text=True, timeout=60)
    return frozenset(asked.stdout.replace("(", " ").replace(")", " ").split())
