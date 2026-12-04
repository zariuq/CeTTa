import sys
sys.path.insert(0, __file__.rpartition("/")[0] + "/_modules")
import lowered_mod as m


def caller(a, b, c, d):
    return m.wide(a, b, c, d, not a and not b)


print(caller(1, 2, 3, 0), m.wide(5, 6, 7, 8))
c = m.Counter(3)
print(c.bump(), c.bump(4), list(m.gen(5)), m.pad("42"), m.outer(3)(2))


def frames(e):
    tb = e.__traceback__
    out = []
    while tb is not None:
        out.append((tb.tb_frame.f_code.co_name, tb.tb_lineno, tb.tb_frame.f_code.co_filename.rpartition("/")[2]))
        tb = tb.tb_next
    return out


try:
    m.outer(2)(5)
except ValueError as e:
    print("imported:", e, frames(e))
try:
    m.pad(5)
except AttributeError as e:
    print("attribute:", e, frames(e))
try:
    "abc".zfill("x")
except TypeError as e:
    print("prelude:", e, frames(e))
for i in range(3):
    try:
        m.fail(i + 2)
        print("ok", i)
    except ValueError as e:
        print("loop", i, frames(e))

# the module edited after its import: imported again it is compiled again
path = "edited_mod.py"
with open(path, "w") as f:
    f.write("def val():\n    return 1\n")
sys.path.insert(0, "")
import edited_mod
print("first", edited_mod.val())
with open(path, "w") as f:
    f.write("def val():\n    return 2 + 3\n\n\ndef boom():\n    raise KeyError('edited')\n")
del sys.modules["edited_mod"]
import edited_mod
print("again", edited_mod.val())
try:
    edited_mod.boom()
except KeyError as e:
    print("edited:", repr(e), frames(e))
m.outer(4)(3)
