#!/usr/bin/env python3
"""A program says the same whether or not it declares the digits of its numbers.

`(binary-digits ZERO EVEN ODD)` lets the store keep a number as one entry
(native/tcalc/tcalc_digits.h). Nobody who looks at a term may notice. So names
that a page has anyway are taken for digits: every closed list (HEAD ZERO) of
two names in it makes HEAD the digit one and ZERO zero, and another head of the
page becomes the digit zero. Rules, inferences, sorts, binders, collections and
sessions of these pages then meet numbers in all places where they look at a
term. What the page says stays as it was, but for the count of the work.

usage: check_declared_digits.py RUNNER [PAGE ..]
where RUNNER is tests/tcalc/tcalc_main.c, compiled. Without pages all of this
directory are taken."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TOKEN = re.compile(r'\s+|;[^\n]*|"(?:[^"\\]|\\.)*"|[()]|[^\s()";]+')
COUNTS = re.compile(r"\((?:work|states) \d+\)")
MOST = 3  # declarations for each page

# What the calculus reads itself when it stands at the head of a list.
WORDS = set("""absent admit arguments ask backend budget by canonical check collection conclusion congruence context count
derive equal equation family first fresh from given halt host-rel in infer make matches mode native-binder observe
object-signature out parameters parents premises prove put query read region result result-sort rewrite rule schedule sequent
sorts step store take tcalc tell telescope to under when where with""".split())

# A declaration that cannot be one of digits is an error, and nothing else is said.
REFUSED = ['(binary-digits "Zero" "Even")', '(binary-digits "Zero" "Even" "Even")', '(binary-digits "Even" "Even" "Odd")',
           '(binary-digits ("Even") "Even" "Odd")', '(binary-digits ("Zero" "Zero") "Even" "Odd")',
           '(binary-digits "Zero" ("Even") "Odd")', '(binary-digits "Zero" $even "Odd")', '(binary-digits 0 "Even" "Odd")',
           '(binary-digits zero @even odd)', '(binary-digits "Zero" "Even" "Odd") (binary-digits "Zero" "Odd" "Even")']


def forms(text):
    """The lists of a page and what stands in them, as lists of Python."""
    outer, around = [], []
    for token in TOKEN.findall(text):
        if token == "(":
            around.append(outer)
            outer.append([])
            outer = outer[-1]
        elif token == ")":
            if not around: break
            outer = around.pop()
        elif not token.isspace() and token[0] != ";":
            outer.append(token)
    return around[0] if around else outer


def is_name(form):
    return isinstance(form, str) and form[0] not in "$?&@#^" and not re.fullmatch(r"-?\d+(\.\d*)?", form) and form[-1] != "."


def digits_of(page):
    """The names that can be digits, those that stand together most often first."""
    heads, pairs, left = Counter(), Counter(), forms(page)
    while left:
        form = left.pop()
        if isinstance(form, str): continue
        left += form
        if len(form) != 2 or not is_name(form[0]) or form[0] in WORDS: continue
        heads[form[0]] += 1
        zero = form[1]
        if is_name(zero): pairs[form[0], zero, zero] += 1
        elif len(zero) == 1 and isinstance(zero, list) and is_name(zero[0]) and zero[0][0] == '"':
            pairs[form[0], zero[0], f"({zero[0]})"] += 1
    for (odd, name, zero), _ in pairs.most_common(MOST):
        even = next((head for head, _ in heads.most_common() if head not in (odd, name)), "another-digit")
        yield f"(binary-digits {zero} {even} {odd})"


def run(runner, options, page):
    done = subprocess.run([runner, *options, page], capture_output=True, text=True, errors="replace", timeout=600)
    return COUNTS.sub("", done.stdout + done.stderr).replace(str(page), "PAGE"), done.returncode


def main():
    runner = Path(sys.argv[1]).resolve()
    pages = [Path(page) for page in sys.argv[2:]] or sorted([*HERE.glob("*.tcalc"), *HERE.glob("higher_order/*.tcalc")])
    used = declared = 0
    with tempfile.TemporaryDirectory() as directory:
        changed = Path(directory) / "page.tcalc"
        for page in pages:
            text = page.read_text()
            profile = re.match(r"; profile: (.*)", text)
            options = profile[1].split() if profile else []
            said, before = None, declared
            if "(binary-digits " in text: continue
            for declaration in digits_of(text):
                if said is None: said = run(runner, options, page)
                changed.write_text(f"{text}\n{declaration}\n")
                now = run(runner, options, changed)
                declared += 1
                if now == said: continue
                for was, line in zip(said[0].splitlines(), now[0].splitlines()):
                    if was != line: break
                else: was, line = f"exit {said[1]}", f"exit {now[1]}"
                sys.exit(f"FAIL: {page} with {declaration}\n  without it: {was[:300]}\n  with it:    {line[:300]}")
            used += declared > before
        for declaration in REFUSED:
            changed.write_text(f'(a "Zero")\n{declaration}\n')
            text, status = run(runner, [], changed)
            if not status or "error: 2:" not in text or "(outcome" in text:
                sys.exit(f"FAIL: {declaration} is taken: {text}")
    print(f"PASS: {declared} declarations of digits change nothing in what {used} pages say, and {len(REFUSED)} are refused")


if __name__ == "__main__": main()
