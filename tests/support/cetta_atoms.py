"""Reads the atoms CeTTa prints, for suites that compare whole values.

An expression is a list, a string its bytes, an integer an int, a float
canonical_float of it, and any other word "Word:" before its text.  Each
dialect's printed forms read alike, except that a boolean stays the word the
dialect writes: boolean(value, dialect) is the one to expect.
"""
import math
import re

_ESCAPE = re.compile(rb'\\x([0-9a-fA-F]{2})|\\(.)', re.S)
_TOKEN = re.compile(rb'\s*(?:([()])|"((?:[^"\\]|\\.)*)"|([^\s()"]+))', re.S)
_PLAIN = {b"n": b"\n", b"t": b"\t", b"r": b"\r"}


def atoms(data: bytes) -> list:
    """The expressions printed in data."""
    stack, found = [], []
    for match in _TOKEN.finditer(data):
        bracket, string, word = match.groups()
        if bracket == b"(":
            stack.append([])
            continue
        if bracket == b")":
            value = stack.pop() if stack else []
        elif string is not None:
            value = _ESCAPE.sub(lambda m: bytes([int(m[1], 16)]) if m[1] else _PLAIN.get(m[2], m[2]), string)
        else:
            value = _word(word.decode("utf-8", "replace"))
        (stack[-1] if stack else found).append(value)
    return found


def _word(word: str):
    if re.fullmatch(r"-?[0-9]+", word):
        return int(word)
    special = re.fullmatch(r"(-?)(?:(?:1\.0)?(inf)|(?:1\.5)?(nan))", word.lower())
    if special:
        return canonical_float(float(special[1] + (special[2] or special[3])))
    if re.fullmatch(r"-?[0-9.]+(?:[eE][-+]?[0-9]+)?", word):
        return canonical_float(float(word))
    return "Word:" + word


def canonical_float(value: float) -> str:
    return "Float:nan" if math.isnan(value) else "Float:" + value.hex()


def boolean(value: bool, dialect: str) -> str:
    return "Word:" + (str(value).lower() if dialect == "petta" else str(value))
