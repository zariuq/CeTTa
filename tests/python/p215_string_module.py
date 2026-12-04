import string
import _string
import string.templatelib as tl
from string import templatelib

print(string.ascii_letters, string.digits, string.hexdigits, string.octdigits)
print(repr(string.whitespace), string.punctuation)
print(repr(string.printable))
print(string.capwords(" aBc  dEf "), string.capwords("a-b-c", "-"))
print(string.__all__)
print(tl is templatelib, tl.__name__, tl.__package__, sorted(n for n in dir(tl) if not n.startswith("__")))
print(string.__name__, string.__package__, type(string.__path__).__name__)
print(list(_string.formatter_parser("a{0!r:>5}b{{c}}d{x.y[0]}{}")))
print(list(_string.formatter_parser("")))
print(list(_string.formatter_parser("{:{w}}")))
first, rest = _string.formatter_field_name_split("a.b[0][k]")
print(first, list(rest))
first, rest = _string.formatter_field_name_split("12.x")
print(repr(first), list(rest))
first, rest = _string.formatter_field_name_split("")
print(repr(first), list(rest))
for bad in ("a{", "a}", "{0!}", "{0!rx}", "{0:{"):
    try:
        print(list(_string.formatter_parser(bad)))
    except ValueError as e:
        print("ValueError", e)
for bad in ("a[", "a.", "a[]", "a.b[0]x"):
    try:
        f, r = _string.formatter_field_name_split(bad)
        print(repr(f), list(r))
    except ValueError as e:
        print("ValueError", e)
fmt = string.Formatter()
print(fmt.format("{0}-{x}-{1!r:>5}", 1, "b", x=2))
print(fmt.format("{}{}", "a", "b"), fmt.vformat("{a[0]}", (), {"a": [7]}))
print(fmt.format("{0:{1}}", 3.5, ">8"))
try:
    fmt.format("{}{0}", 1)
except ValueError as e:
    print("ValueError", e)


class Upper(string.Formatter):
    def format_field(self, value, format_spec):
        return format(value, format_spec).upper()


print(Upper().format("{0} and {1:x}", "ab", 255))
print(type(_string.formatter_parser("")).__name__)
print(_string.__name__, "_string" in __import__("sys").builtin_module_names)
