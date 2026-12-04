# cmath: the basics
import cmath
print(cmath.pi, cmath.e, cmath.tau, cmath.inf, cmath.infj, cmath.nan, cmath.nanj)
print(cmath.sqrt(-1), cmath.sqrt(4), cmath.sqrt(3 + 4j), cmath.sqrt(-4 + 0j), cmath.sqrt(0j))
print(cmath.exp(0), cmath.exp(1j * cmath.pi).real, round(cmath.exp(1j * cmath.pi).imag, 12))
print(cmath.log(1), cmath.log(-1), cmath.log(1j), cmath.log(100, 10), cmath.log10(1000), cmath.log(8, 2))
print(cmath.phase(-1), cmath.phase(1j), cmath.phase(-1 - 0j), cmath.phase(complex(-1.0, -0.0)), cmath.phase(0))
print(cmath.polar(1j), cmath.polar(-2), cmath.rect(2, 0), cmath.rect(1, cmath.pi / 2).real < 1e-15)
print(cmath.isfinite(1 + 1j), cmath.isinf(complex(float("inf"), 0)), cmath.isnan(complex(0, float("nan"))))
print(cmath.isclose(1 + 1j, 1 + 1.0000000001j), cmath.isclose(1j, 2j), cmath.isclose(0j, 1e-10j, abs_tol=1e-9))
z = cmath.sqrt(2j)
print(z, z * z, abs(z * z - 2j) < 1e-15)
try:
    cmath.log(0)
except ValueError as e:
    print("ValueError:", e)
try:
    cmath.sqrt("x")
except TypeError as e:
    print("TypeError:", e)
