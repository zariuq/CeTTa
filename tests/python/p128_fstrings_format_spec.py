x = 42
name = "World"
pi = 3.14159265
print(f"Hello, {name}! x={x} pi={pi:.2f} {x!r} {name!r:>10}|")
print(f"{x:5d}|{x:<5}|{x:^7}|{x:05}|{-x:+06}|{x:x}|{x:#x}|{x:#X}|{x:b}|{x:o}|{x:#o}")
print(f"{1234567:,}|{1234567:_}|{0xdeadbeef:_x}|{1234567:012,}|{-1234.5678:,.2f}")
print(f"{pi:e}|{pi:.3e}|{pi:g}|{1e-5:g}|{1234567.0:g}|{pi:10.4f}|{pi:<10.2f}|{pi:%}|{0.25:.0%}")
print(f"{1.0}|{1e16}|{1.5:.3}|{12.0:.2}|{float('inf'):f}|{float('nan'):F}|{-0.0:z.1f}|{-0.0001:z.2f}")
print(f"{'ab':*^9}|{'abc':.2}|{'ab':05}|{65:c}|{True}|{True:d}|{None}|{[1, 2]}")
print(format(255, "08b"), format(3.5), format("s", ">3"), bin(10), oct(-8), hex(255), ascii("héllo€"))
print(chr(65), ord("A"), ord("€"), f"{'x' if x > 1 else 'y'}", f"{x}{x}", f"")
w, p = 10, 3
print(f"{pi:{w}.{p}f}|{name:{'>'}{w}}")
class Money:
    def __format__(self, spec):
        return "$" + format(5, spec)
print(f"{Money():>4}", format(Money(), "03"))
for spec in ["5.2s", ".2d", "z5d", "=5s", "+s", "#s", ",s", "_c"]:
    try:
        format("ab" if "s" in spec else 5, spec)
    except (ValueError, TypeError) as e:
        print(spec, type(e).__name__, e)
try:
    format(object(), "5")
except TypeError as e:
    print(e)
try:
    format(1, 5)
except TypeError as e:
    print(e)
print(f"{3.0:#.0f}|{3.0:#.0e}|{3.0:#g}|{0.0001:#.3g}|{123456789.0:#.3g}")
print(f"{12345.678:_.2f}|{1e300:,.0f}"[:40])
