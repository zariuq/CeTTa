# cmath over its special values and ordinary ones, every result printed with
# its repr or its exception: sqrt, exp, log (with bases), log10, phase, polar,
# rect, isfinite, isinf, isnan, isclose and the constants.
import cmath

specials = [0.0, -0.0, 1.0, -1.0, 0.5, -2.5, 1e-310, -1e-310, 1e308, -1e308, 1.7976931348623157e308,
            float("inf"), float("-inf"), float("nan"), 0.71, 1.73, 0.9, 1e-200, 3.0, 4.0, 709.0, 710.0, -800.0]

state = 11


def bits():
    # a 64-bit linear congruential sequence
    global state
    state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
    return state


def double():
    # an ordinary double from 52 bits of mantissa, an exponent and a sign
    b = bits()
    mantissa = b & ((1 << 52) - 1)
    exponent = (b >> 52) % 64 - 32
    sign = "-" if b >> 63 else ""
    return float.fromhex(sign + "0x1." + format(mantissa, "013x") + "p" + str(exponent))


def show(f):
    try:
        return repr(f())
    except Exception as e:
        return type(e).__name__ + ": " + str(e)


points = [complex(a, b) for a in specials for b in specials]
points += [complex(double(), double()) for _ in range(30)]
points += [complex((bits() % 2001 - 1000) / 100, (bits() % 2001 - 1000) / 100) for _ in range(30)]
for z in points:
    row = [show(lambda: getattr(cmath, name)(z)) for name in
           ("sqrt", "exp", "log", "log10", "phase", "polar", "isfinite", "isinf", "isnan")]
    row.append(show(lambda: cmath.log(z, 10)))
    row.append(show(lambda: cmath.log(z, 1)))
    print(repr(z), " ".join(row))
for r in specials:
    print(repr(r), " ".join(show(lambda: cmath.rect(r, phi)) for phi in specials))
for a in points[:20]:
    print(" ".join(show(lambda: cmath.isclose(a, b)) for b in points[200:215]))
print(show(lambda: cmath.sqrt("x")), show(lambda: cmath.isclose(1, 1, rel_tol=-1)))
for c in ("pi", "e", "tau", "inf", "infj", "nan", "nanj"):
    print(c, repr(getattr(cmath, c)))
