# math in 3.15: domain errors that name the input, log of a big int by fma, gamma and
# lgamma (Lanczos), fma, fmax/fmin (glibc), signbit, isnormal, issubnormal, sumprod, the
# math.integer submodule; module objects made by their type
import math, sys
M = type(sys)
for a, k in (((), {}), ((1,), {}), (('a', 'd', 3), {}), (('a',), {'doc': 'D'}), (('a',), {'x': 1})):
    try:
        m = M(*a, **k); print(repr(m), m.__doc__, sorted(m.__dict__))
    except Exception as e: print(type(e).__name__, e)
m = M.__new__(M); print(sorted(m.__dict__), repr(m))
class S(M): pass
s = S('s', 'sd'); print(type(s).__name__, s.__name__, s.__doc__)
print(math.log(2**2000), math.log2(2**2000), math.log10(10**400), math.log(2**1100, 3))
for f, a in ((math.log, (0,)), (math.log, (-2.0,)), (math.sqrt, (-1,)), (math.acos, (2,)), (math.asin, (-1.5,)), (math.acosh, (0.5,)), (math.atanh, (1,)), (math.cos, (math.inf,)), (math.sin, (-math.inf,)), (math.tan, (math.inf,)), (math.log1p, (-1,)), (math.log1p, (-2,)), (math.gamma, (0,)), (math.gamma, (-3,)), (math.lgamma, (-2,)), (math.gamma, (172,)), (math.lgamma, (1e308,)), (math.pow, (0, -1)), (math.log, (8, 1)), (math.log, (8, 0)), (math.log2, (-1,)), (math.log10, (0.0,)), (math.fma, (1e308, 10, 0)), (math.fma, (math.inf, 0, 1)), (math.factorial, (-1,)), (math.sumprod, ([1], [1, 2]))):
    try: print(f.__name__, a, f(*a))
    except Exception as e: print(f.__name__, a, type(e).__name__, e)
print(math.gamma(0.5), math.gamma(-0.5), math.gamma(171.5), math.lgamma(-2.5), math.gamma(1e-21), math.lgamma(1e-21), math.gamma(-200.5), math.gamma(25), math.gamma(-1e-300), math.lgamma(0.5), math.lgamma(100.25), math.gamma(-170.5), math.gamma(3.7), math.lgamma(-0.1))
z = (0.0, -0.0, 1.0, math.nan, -math.inf)
for a in z:
    print([(repr(math.fmax(a, b)), repr(math.fmin(a, b))) for b in z])
print(math.signbit(-0.0), math.signbit(0.0), math.signbit(math.copysign(math.nan, -1)), math.isnormal(5e-324), math.issubnormal(5e-324), math.isnormal(0.0), math.issubnormal(0.0), math.isnormal(math.inf), math.isnormal(2.2250738585072014e-308), math.issubnormal(2.225073858507201e-308))
print(math.fma(2, 3, 4), math.fma(0.1, 10, -1), math.sumprod([1, 2], [3, 4]), math.sumprod([1.5, 2], [3, 0.1]), math.sumprod([0.1] * 10, [0.1] * 10), math.sumprod([2**70, 1], [3, 0.5]), math.sumprod([1, 2.5, True], [4, 2, 0.25]), math.sumprod([], []))
print(math.integer.__name__, math.gcd.__module__, math.gcd is math.integer.gcd, 'math.integer' in sys.modules, '_math_integer' in sys.modules, math.integer.isqrt(17), math.factorial.__module__, math.sqrt.__module__ if hasattr(math.sqrt, '__module__') else None)
import sys
M = type(sys)
d = M.__dict__["__dict__"]
print(type(d).__name__, repr(d))
m = M("x")
try:
    m.__dict__ = {}
except Exception as e:
    print(type(e).__name__, e)
print(sys.__dict__ is vars(sys), len(sys.__dict__) > 5)
