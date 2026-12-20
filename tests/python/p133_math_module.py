import math
print(math.pi, math.e, math.tau, math.inf, math.nan)
print(math.sqrt(2), math.exp(1), math.log(10), math.log(8, 2), math.log2(1024), math.log10(1000), math.log1p(1e-10))
print(math.sin(1), math.cos(1), math.tan(1), math.asin(0.5), math.acos(0.5), math.atan(1), math.atan2(1, -1), math.atan2(0.0, -0.0))
print(math.sinh(1), math.cosh(1), math.tanh(1), math.asinh(1), math.acosh(2), math.atanh(0.5), math.erf(0.5), math.erfc(0.5))
print(math.floor(3.7), math.ceil(3.2), math.trunc(-3.7), math.floor(-2), math.fabs(-3), math.copysign(3, -0.0), math.fmod(7, 3), math.remainder(7, 3))
print(math.isnan(math.nan), math.isinf(-math.inf), math.isfinite(1e308), math.isclose(1.0, 1.0 + 1e-10), math.isclose(1, 1.1))
print(math.gcd(12, 18, 27), math.lcm(4, 6), math.factorial(20), math.isqrt(10**20 + 1), math.comb(10, 3), math.perm(5, 2), math.perm(4))
print(math.prod([1, 2, 3, 4]), math.fsum([0.1] * 10), sum([0.1] * 10), math.fsum([1e100, 1.0, -1e100, 1e-100]), math.fsum([1e-16, 1, 1e16]))
print(math.hypot(3, 4), math.hypot(1, 1, 1), math.dist((0, 0), (3, 4)), math.hypot(1e-320, 1e-320), math.hypot())
print(math.degrees(math.pi), math.radians(180), math.pow(2, 10), math.pow(2, -1), math.pow(-8, 1/3) if False else math.pow(0.0, 0))
print(math.frexp(8.0), math.ldexp(0.5, 4), math.modf(-3.5), math.modf(math.inf), math.ulp(1.0), math.nextafter(1.0, 2.0), math.cbrt(-8), math.exp2(10))
print(math.log(2**2000), math.log2(2**2000), math.log10(10**400))
for f, args in [(math.sqrt, (-1,)), (math.log, (0,)), (math.log, (-1,)), (math.exp, (1000,)), (math.factorial, (-1,)), (math.factorial, (2.0,)),
                (math.pow, (0.0, -1)), (math.pow, (10.0, 400)), (math.acos, (2,)), (math.isqrt, (-1,)), (math.comb, (-1, 2)), (math.ldexp, (1.0, 2000)),
                (math.isclose, (1, 2, )), (math.sqrt, ("x",)), (math.fsum, ([math.inf, -math.inf],)), (math.floor, (math.inf,))]:
    try:
        print(f.__name__, f(*args))
    except (ValueError, OverflowError, TypeError) as e:
        print(f.__name__, type(e).__name__, e)
try:
    math.isclose(1, 2, rel_tol=-1)
except ValueError as e:
    print(e)
print(sum([0.1] * 10), sum([1, 2.5, 3]), sum([1e100, 1.0, -1e100]), sum([], 5), sum(range(10)), sum([True, True]), sum([[1], [2]], []))
try:
    sum(["a"], "")
except TypeError as e:
    print(e)
print(pow(2, 10), pow(2, 10, 1000), pow(3, -1, 7), pow(2.0, 3), (255).bit_length(), (-255).bit_count())
try:
    pow(2, 3, 0)
except ValueError as e:
    print(e)
try:
    pow(2, -1, 4)
except ValueError as e:
    print(e)
