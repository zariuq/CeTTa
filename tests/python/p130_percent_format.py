print("%s and %r" % ("a", "b"), "%d%%" % 50, "%5.1f|%-6d|%+d|% d|%05d|%x|%#X|%#o|%e|%.3g" % (3.14159, 42, 7, 7, -42, 255, 255, 8, 12345.678, 0.000123))
print("%(name)s is %(age)d" % {"name": "Ann", "age": 30}, "%c%c" % (72, "i"), "%s" % [1, 2], "%s" % (1,))
print("%*d|%-*s|%.*f" % (5, 42, 4, "ab", 2, 3.14159), "%10.4s|" % "abcdefg", "%i %u" % (3.9, -2))
print("%s" % None, "%r" % "x", "%a" % "é", "%5s|%-5s|" % ("ab", "cd"), "%08.3f" % -3.14159, "%+.2e" % 12345.6789)
class Obj:
    def __str__(self):
        return "OBJ"
print("%s" % Obj(), "[%s]" % (Obj(),))
for fmt, args in [("%d", "x"), ("%x", 1.5), ("%s %s", (1,)), ("%s", (1, 2)), ("%z", 1), ("%", 1), ("%(a", {"a": 1}),
                  ("%(a)s", (1,)), ("%c", "ab"), ("%c", 1114112), ("%f", "s"), ("%*d", ("a", 1))]:
    try:
        print(fmt, "->", fmt % args)
    except (TypeError, ValueError, OverflowError, KeyError) as e:
        print(fmt, type(e).__name__, e)
