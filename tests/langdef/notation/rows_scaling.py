#!/usr/bin/env python3
"""The cost of reading a text, and of printing it again, grows with its length.

Usage: rows_scaling.py CETTA_BINARY

A text of each kind is read at three lengths. What the two longer ones cost
beyond the shortest gives the degree of the growth, the power of the length that
the cost follows. It has to be nearer to the degree of its kind than to the next.
This is 1, but for operands side by side with no word between them, a text with
millions of trees:

  3  if nothing orders the trees. The parser keeps them all in one forest, and
     the first two readings that differ are enough to refuse the text.
  5  if one reading is right. Every part of the forest is read once for each
     place where a row can begin.
"""
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(ROOT, "tests", "support"))
from instruction_count import instructions  # noqa: E402

LANGUAGES = ("petta", "he")

# A text that comes back as it was
PRINTED = """!(import! &self (library lang))
!(lang:use page "tests/langdef/notation/{page}.module" "{theory}")
(= (printed $term) (lang:repr page $term))
!(println! (if (== (printed (lang:parse page r#"{text}"#)) r#"{text}"#) same another))
"""
# A text with two readings
REFUSED = """!(import! &self (library lang))
!(lang:use page "tests/langdef/notation/{page}.module" "{theory}")
!(println! (case (lang:parse page r#"{text}"#) (((LangTextRefusedV1 $why) refused) ($term read))))
"""
# Words that keep their line and column; the last one is right
PLACED = """!(import! &self "{root}/tests/langdef/bnf/grammars.metta")
!(let* (($syntax (words:syntax "position token Word letter+ ; Text . S ::= [Word] \\".\\" Word ; separator Word \\"\\" ;" "S"))
        ($parser (langdef:compile-parser $syntax {theory})) ((ParserAcceptedV1 $trees $span) (langdef:parser-parse-text $parser "{text}"))
        ((LbnfAstNodeV1 $c $label $s (LCons $words (LCons (LbnfAstTokenV1 $k $lexical $value (LbnfTokenPositionV1 $line $column) $o $raw) $none)))
         (car-atom $trees)))
   (println! (line $line column $column)))
"""


def words(count):
    return "\\n".join(["ab cd"] * (count // 2)) + " . ef"


def calls(count):
    return "when c => each x => " + "x c c x x " * count + "x"


ROWS = {"petta": (1, 40, 320), "he": (1, 10, 40)}
NAMES = {"petta": (3, 40, 160), "he": (3, 10, 40)}
CALLS = {"petta": (0, 2, 4), "he": (0, 1, 2)}
WORDS = {"petta": (2, 4000, 16000), "he": (2, 4000, 16000)}
CASES = {
    "a sum": (PRINTED, "orders", "Ordered", lambda n: " + ".join(["1"] * n), 1, ROWS),
    "operators in turn": (PRINTED, "orders", "Ordered", lambda n: "1 + 1 * 1 ^ " * n + "1", 1, ROWS),
    "nested brackets": (PRINTED, "orders", "Ordered", lambda n: "1 * (" * n + "1 + 1" + ")" * n, 1, ROWS),
    "a row without words": (PRINTED, "orders", "Sequence", lambda n: "nil " * n + "stop", 1, ROWS),
    "nested functions": (PRINTED, "rules", "Calculus",
                         lambda n: "".join(f"fun x{i} : Type => " for i in range(n)) + "x0", 1, ROWS),
    "names behind their bodies": (PRINTED, "orders", "Safe",
                                  lambda n: "(" * (n - 1) + "1" + ")".join(f" + x{i} where x{i} = 1" for i in range(n)), 1, ROWS),
    "names behind each other": (PRINTED, "orders", "Safe",
                                lambda n: " = (".join(f"x{i} where x{i}" for i in range(n)) + " = 1" + ")" * (n - 1), 1, ROWS),
    "names with two readings": (REFUSED, "orders", "Calls", lambda n: " ".join(f"a{i}" for i in range(n)), 3, NAMES),
    "names with one reading": (PRINTED, "orders", "OrderedCalls", calls, 5, CALLS),
    "words and their places": (PLACED, "", "auto", words, 1, WORDS),
    "words and their places, any grammar": (PLACED, "", "general", words, 1, WORDS),
}
ANSWERS = {PRINTED: lambda n: ["same"], REFUSED: lambda n: ["refused"],
           PLACED: lambda n: ["(line", str(max(n // 2, 1)), "column", "9)"]}


def cost(binary, language, program, page, theory, text, size):
    options = ("--lang", language, "--profile", "extended", "--no-results")
    source = program.format(root=ROOT, page=page, theory=theory, text=text(size))
    return instructions(binary, source, ANSWERS[program](size), options)


def main():
    binary = os.path.abspath(sys.argv[1])
    os.chdir(ROOT)
    failed = False
    for language in LANGUAGES:
        for name, (program, page, theory, text, degree, sizes) in CASES.items():
            least, short, long = sizes[language]
            one, small, large = (cost(binary, language, program, page, theory, text, n) for n in (least, short, long))
            growth = (large - one) / (small - one)
            measured = math.log(growth, long / short)
            wrong = measured > degree + 0.5
            failed = failed or wrong
            print(f"{'FAIL' if wrong else 'PASS'}: {language}, {name}: {long} instead of {short} cost {growth:.1f} times "
                  f"as much, degree {measured:.2f} of {degree}", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
