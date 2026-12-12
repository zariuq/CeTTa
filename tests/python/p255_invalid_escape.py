# Invalid escape sequence SyntaxWarnings across str, bytes, f-strings,
# compile(), eval(), and ast.parse(), plus byte octal wrap (% 256).
import ast
import io
import sys
import warnings

top_escape = "\q"
print("TOP:", repr(top_escape))

old_err = sys.stderr
buf = io.StringIO()
sys.stderr = buf
compile('"\\q"', "<stderr_case>", "eval")
sys.stderr = old_err
print("STDERR_CAP:", repr(buf.getvalue()))

cases = [
    ("str_q", '"\\q"', "eval"),
    ("bytes_q", 'b"\\q"', "eval"),
    ("str_8", '"\\8"', "eval"),
    ("str_oct400", '"\\400"', "eval"),
    ("bytes_oct400", 'b"\\400"', "eval"),
    ("bytes_u", 'b"\\u0041"', "eval"),
    ("multi_one_tok", '"\\a\\q\\z"', "eval"),
    ("raw_no_warn", 'r"\\q"', "eval"),
    ("fstr_q", 'f"\\q{1}"', "eval"),
    ("concat_two", '"\\q" "\\z"', "eval"),
    ("triple_ml", '"""line1\n\\q\nline3"""', "eval"),
    ("valid_oct", '"\\377"', "eval"),
]

for label, src, mode in cases:
    with warnings.catch_warnings(record=True) as ws:
        warnings.simplefilter("always")
        code = compile(src, "<case>", mode)
        val = eval(code)
    print(label, "COMPILE:", [(w.category.__name__, str(w.message), w.lineno) for w in ws], repr(val))

    with warnings.catch_warnings(record=True) as ws2:
        warnings.simplefilter("always")
        tree = ast.parse(src, "<case>", mode)
    print(label, "AST:", [(w.category.__name__, str(w.message), w.lineno) for w in ws2], type(tree).__name__)

with warnings.catch_warnings(record=True) as ws3:
    warnings.simplefilter("always")
    ns = {}
    exec('x = "\\q"\ny = b"\\400"\n', ns)
print("EXEC:", [(w.category.__name__, str(w.message), w.lineno) for w in ws3], repr(ns["x"]), list(ns["y"]))
