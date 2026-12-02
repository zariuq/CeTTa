# The order and lines of invalid escape SyntaxWarnings as CPython's parser
# emits them: a string's at once, a format spec's piece at once, an f- or
# t-string's other text pieces at its end, counted from the line of its
# closing quote; the lexer's for a backslash before a brace as it reads the
# piece; every parser warning before the compiler's.
import ast
import warnings


def warned(src, mode="exec", parse=False):
    with warnings.catch_warnings(record=True) as ws:
        warnings.simplefilter("always")
        if parse:
            ast.parse(src, "<case>", mode)
        else:
            compile(src, "<case>", mode)
    return [(w.lineno, str(w.message).split(" is an ")[0]) for w in ws]


cases = [
    ("plain", 'x = "\\d"\n'),
    ("nested_first", 'x = f"\\d{\'\\e\'}\\g"\n'),
    ("lexer_brace_first", 'x = 1\nx = f"\\d\\{x}"\n'),
    ("spec_first", 'def g(x):\n    return f"{x:\\e}\\d"\n'),
    ("concat_mixed", 'x = "\\d" f"\\e{\'\\g\'}" "\\h"\n'),
    ("end_quote_line", 'y = 1\nx = f"""\nabc {y}\n\\d\n"""\n'),
    ("end_quote_two", 'x = 1\nx = f"""{x}\n\\d{x}\n\\e"""\n'),
    ("spec_own_line", 'def g(x):\n    return f"""{x:\n\\d}"""\n'),
    ("deep", 'def g(x, y):\n    return f"{x:{f\'\\d{y:\\e}\'}\\g}\\h"\n'),
    ("multiline_mixed", 'def g(x, y):\n    return f"""a\\d\n{x:\n\\e}{\'\\g\'\n}\n\\h"""\n'),
    ("raw_then_brace", 'x = 1\nx = rf"\\d{x}" f"\\{x}"\n'),
    ("doubled_brace", 'x = 1\nx = f"a\\{{b\\d"\n'),
    ("close_brace", 'x = 1\nx = f"\\}}{x}"\n'),
    ("spec_close_brace", 'def g(x):\n    return f"{x:\\d\\}"\n'),
    ("named_escape", 'x = 1\nx = f"\\N{BULLET}{x}\\d"\n'),
    ("non_ascii_after_backslash", 'x = "\u00e4\\\u00e4\\d"\n'),
    ("continuation", 'def g(x):\n    return f"a\\\n\\d{x}"\n'),
    ("template", 'def g(x):\n    return t"\\d{x:\\e}"\n'),
    ("bytes_u_and_octal", 'x = b"\\u0041"\ny = b"\\400\\d"\n'),
    ("twice_one_line", 'x = "\\d" + "\\d"\n'),
    ("parser_before_compiler", 'x = 1 is 1; y = "\\d"\n'),
    ("finally_after_parser", 'def f():\n  try:\n    pass\n  finally:\n    return "\\d"\n'),
]
for label, src in cases:
    print(label, warned(src))
print("parse", warned('x = 1 is 1; y = f"\\d{0}"\n', parse=True))
print("eval", warned('"\\d" + f"\\e{0:\\g}"', mode="eval"))
