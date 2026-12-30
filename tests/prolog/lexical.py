"""Compare the reader and the writer with the syntax table of ISO's working group.

    https://www.complang.tuwien.ac.at/ulrich/iso-prolog/conformity_testing

Give a saved copy of that page. Each row has a query, the answer of the
standard and the answers of other systems, whose colour tells whether they
conform. An answer agrees if it is the one of the standard or, where the
standard leaves room, one that another conforming system gives. The query goes
to the toplevel as it stands. Where the standard requires a syntax error, the
iso profile gives a value in the rows of EXTENSIONS, as 5.5.1 permits.
"""
import argparse
import html
import re
import select
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("cetta", type=Path)
parser.add_argument("page", type=Path)
parser.add_argument("--profile", choices=["iso", "iso-strict", "swi"], default="iso-strict")
parser.add_argument("--row", action="append", help="only this row, with what it gives")
args = parser.parse_args()
command = [args.cetta.resolve(), "--lang", "prolog", "--profile", args.profile, "--repl"]


# What the iso profile answers where the standard has a syntax error. It has the
# escapes \\e, \\d and \\u, exponents without a fraction, and operators as operands.
EXTENSIONS = {
    "17": r"'\x1B\'", "19": "C = 27", "21": "C = 127", "47": "", "78": "", "82": "", "83": "",
    "84": "", "86": "", "87": "-(-(=),1)", "88": "-(-(=),1)", "89": "-(;)", "92": "false.",
    "106": "X = \\", "134": "{- ((=)xf1)}", "148": "fy(yf)", "161": "f(f)", "162": "p(p(1,p),2)",
    "235": "1=(f)", "241": r"'\x7F\'", "312": "!", "313": "!", "314": "[33]", "349": "','(-,1)",
}


def text_of(cell):
    cell = re.sub(r"(?s)<!--.*?-->", "", cell).strip()
    cell = re.sub(r"(?i)<br[^>]*>\n?", "\n", cell)
    return html.unescape(re.sub(r"<[^>]+>", "", cell)).replace("\xa0", " ").strip()


def rows(page):
    earlier = ""
    for row in re.findall(r"(?is)<tr[^>]*>(.*?)(?=<tr|</tbody|</table|<tfoot)", page):
        cells = re.split(r"(?i)<td", row)[1:]
        cells = [re.match(r"(?s)([^>]*)>(.*)", cell).groups() for cell in cells]
        if len(cells) < 4 or not (number := re.fullmatch(r"\d+", text_of(cells[0][1]))):
            continue
        query, expected = text_of(cells[1][1]), text_of(cells[2][1])
        before = ""
        if query.startswith("/**/"):
            before, query = earlier, query[4:].strip()
        elif expected == "syntax err.":
            # Only the sentences before the wrong one have an effect.
            earlier = "".join(line + "\n" for line in query.split("\n")[:-1])
        else:
            earlier = query + "\n"
        others = {text_of(cell).removesuffix("new").strip()
                  for kind, cell in cells[3:] if "class=good" in kind}
        yield number[0], before, query, expected, others - {"OK", ""}


def session(text):
    result = subprocess.run(command, input=text, capture_output=True, text=True, timeout=20,
                            check=True)
    return result.stdout, result.stderr


def waits(text):
    """Does the toplevel need more input to finish the last sentence?"""
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as process:
        process.stdin.write(b"true.\n")
        for reply in [b"true ;\n", b"false.\n"]:
            if not select.select([process.stdout], [], [], 10)[0]:
                raise TimeoutError("The toplevel did not answer")
            assert process.stdout.readline() == reply
        process.stdin.write((text + "\n").encode())
        ready, _, _ = select.select([process.stdout, process.stderr], [], [], 0.2)
        process.communicate(timeout=10)
        return not ready


def answers(before, query):
    """What the query writes and raises after the sentences BEFORE it."""
    out, err = session(before + query + "\n")
    if before:
        first, errors = session(before)
        assert out.startswith(first) and err.startswith(errors)
        return out[len(first):], err[len(errors):]
    return out, err


OPERATIONS = {"m": "modify", "c": "create"}


def plain(text):
    """The spelling without what the standard leaves open: codes and exponents."""
    text = re.sub(r"\\x([0-9a-fA-F]+)\\", lambda m: chr(int(m[1], 16)), text)
    text = re.sub(r"\\([0-7]+)\\", lambda m: chr(int(m[1], 8)), text)
    text = text.replace("\\a", "\a").replace("\\'", "''").replace("e+", "e")
    return re.sub(r"_\w+", "_", text)


def each_answer(out):
    return [part.removesuffix("true").strip() for part in out.split(" ;\nfalse.\n")]


def said(out):
    return " ".join(part for part in each_answer(out) if part)


def same(found, want):
    found, want = plain(found), plain(want)
    if not re.search(r"(^|\s)[A-Z]\w* ?= ?", want):
        return found == want
    return bindings(found) == bindings(want)


def bindings(text):
    text = text.strip().removesuffix(".").replace(" = ", "=")
    text = re.sub(r"=\(('[^']*')\)", r"=\1", text)
    return sorted(re.split(r", (?=[A-Z]\w*=)", text))


def agrees(want, query, out, err):
    want = want.strip()
    if want in ("syntax err.", "syn. e.", "sy._e.(..)", "err"):
        return "syntax_error(" in err
    if want == "waits":
        return waits(query)
    if re.fullmatch(r"(rep\w*\. err\.|rep\._e\.)", want):
        return "representation_error(" in err
    if want == "ex._e.(..)":
        return "existence_error(" in err
    if domain := re.fullmatch(r"d\._e\.\(op\._s\., (\w+)\)", want):
        return f"domain_error(operator_specifier,{domain[1]})" in err
    if operator := re.fullmatch(r"p\._e\.\((m|c)\.,\s*op?\.?,\s*(.+)\)", want):
        return f"permission_error({OPERATIONS[operator[1]]},operator,{operator[2]})" in err
    if want == "fails":
        return not err and re.search(r"(^|;\nfalse\.\n)false\.\n$", out)
    # What stands behind the last full stop is no part of the query.
    if (err and "." not in query.rsplit("%", 1)[0]) or not out.endswith(" ;\nfalse.\n"):
        return False
    if want == "succeeds":
        return not err
    # Either all that the sentences give, the last one alone or only what it writes.
    whole, last = said(out), each_answer(out)[-2]
    written = re.sub(r"(?s)[A-Z]\w* = .*", "", last)
    return any(same(found, want) for found in (whole, last, written))


different, extended = [], []
total = 0
for number, before, query, expected, others in rows(args.page.read_text(errors="replace")):
    if args.row and number not in args.row:
        continue
    total += 1
    wanted = re.sub(r"[²³°]", "", expected).strip()
    options = [option.removeprefix("e.g.").strip() for option in re.split(r"\s+or\s+", wanted)]
    if wanted == "syntax err./waits":
        options = ["syntax err.", "waits"]
    elif wanted == "syntax/repr. err.":
        options = ["syntax err.", "repr. err."]
    out, err = answers(before, query)
    ours = any(agrees(option, before + query, out, err) for option in options)
    if args.row or not ours:
        allowed = [o for o in sorted(others) if not ours and agrees(o, before + query, out, err)]
        if (args.profile == "iso" and wanted == "syntax err." and not err
                and EXTENSIONS.get(number) == said(out)):
            extended.append(number)
            continue
        if not ours and not allowed:
            different.append(number)
        note = "agrees" if ours else f"as other systems that conform: {allowed}" if allowed else "DIFFERS"
        print(f"{number}: {before + query!r}\n    standard {expected!r}, found {(out + err).strip()!r}, {note}")
if not total or (total < 366 and not args.row):
    raise SystemExit(f"The page has only {total} rows")
if extended:
    print(f"Extensions of {args.profile} in place of a syntax error: {extended}")
print(f"{total - len(different) - len(extended)} of {total} rows agree in {args.profile}, differing: {different}")
if args.profile == "iso" and not args.row and len(extended) != len(EXTENSIONS):
    raise SystemExit(f"No longer extended: {set(EXTENSIONS) - set(extended)}")
raise SystemExit(bool(different))
