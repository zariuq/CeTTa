# The cmath module, as CPython 3.15's Modules/cmathmodule.c defines it, over
# C's libm (the runtime's _cetta_libm and _cetta_libm2 call the C function):
# each function's C99 Annex G value, its special values (an infinite or NaN
# part) from the tables of the C source, its errors where C's errno says so
# (EDOM a ValueError, ERANGE an OverflowError).  An argument is read as
# PyComplex_AsCComplex reads it: a complex number, __complex__'s value, or a
# real number's.

pi = 3.141592653589793
e = 2.718281828459045
tau = 6.283185307179586
inf = float("inf")
nan = float("nan")
infj = _cetta_complex(0.0, inf)
nanj = _cetta_complex(0.0, nan)

_DBL_MIN = 2.2250738585072014e-308
_DBL_MAX = 1.7976931348623157e308
_M_LN2 = 0.6931471805599453
_M_LN10 = 2.302585092994046
_CM_LARGE_DOUBLE = _DBL_MAX / 4.0
_CM_LOG_LARGE_DOUBLE = _cetta_libm("log", _CM_LARGE_DOUBLE)
_CM_SCALE_UP = 53
_CM_SCALE_DOWN = -27
_EDOM = 33
_ERANGE = 34


def _fqn(t):
    # a type's fully qualified name, as CPython's messages give it (%T)
    m = t.__module__
    if m == "builtins" or m == "__main__" or not isinstance(m, str):
        return t.__qualname__
    return m + "." + t.__qualname__


def _real(x):
    # PyFloat_AsDouble: a float, an int, else __float__ or __index__
    if type(x) is float:
        return x
    if isinstance(x, int) or isinstance(x, float):
        return float(x)
    t = type(x)
    if hasattr(t, "__float__") or hasattr(t, "__index__"):
        return float(x)
    raise TypeError("must be real number, not " + t.__name__)


def _c(z):
    # PyComplex_AsCComplex: a complex number's parts; __complex__'s, which
    # must be a complex number; else a real number's and 0
    if isinstance(z, complex):
        b = complex.__complex__(z)
        return b.real, b.imag
    t = type(z)
    if hasattr(t, "__complex__"):
        res = t.__complex__(z)
        if not isinstance(res, complex):
            raise TypeError(_fqn(t) + ".__complex__() must return a complex, not " + _fqn(type(res)))
        res = complex.__complex__(res)
        return res.real, res.imag
    return _real(z), 0.0


def _mk(re, im):
    return _cetta_complex(re, im)


def _finite(x):
    return x == x and x != inf and x != -inf


def _isinf(x):
    return x == inf or x == -inf


def _copysign(x, y):
    return _cetta_libm2("copysign", x, y)


def _math_error(errno):
    # math_error
    if errno == _EDOM:
        return ValueError("math domain error")
    return OverflowError("math range error")


def _special_type(d):
    # special_type: 0 -inf, 1 a negative finite number, 2 -0, 3 +0, 4 a
    # positive finite number, 5 +inf, 6 NaN
    if _finite(d):
        if d != 0:
            return 4 if _copysign(1.0, d) == 1.0 else 1
        return 3 if _copysign(1.0, d) == 1.0 else 2
    if d != d:
        return 6
    return 5 if _copysign(1.0, d) == 1.0 else 0


_P = pi
_P14 = 0.25 * pi
_P12 = 0.5 * pi
_P34 = 0.75 * pi
_N = nan
_U = -9.5426319407711027e33   # a value no finite argument reaches


def _table(rows):
    return [[(rows[i][2 * j], rows[i][2 * j + 1]) for j in range(7)] for i in range(7)]


_EXP_SPECIAL = _table([
    [0., 0., _U, _U, 0., -0., 0., 0., _U, _U, 0., 0., 0., 0.],
    [_N, _N, _U, _U, _U, _U, _U, _U, _U, _U, _N, _N, _N, _N],
    [_N, _N, _U, _U, 1., -0., 1., 0., _U, _U, _N, _N, _N, _N],
    [_N, _N, _U, _U, 1., -0., 1., 0., _U, _U, _N, _N, _N, _N],
    [_N, _N, _U, _U, _U, _U, _U, _U, _U, _U, _N, _N, _N, _N],
    [inf, _N, _U, _U, inf, -0., inf, 0., _U, _U, inf, _N, inf, _N],
    [_N, _N, _N, _N, _N, -0., _N, 0., _N, _N, _N, _N, _N, _N]])

_LOG_SPECIAL = _table([
    [inf, -_P34, inf, -_P, inf, -_P, inf, _P, inf, _P, inf, _P34, inf, _N],
    [inf, -_P12, _U, _U, _U, _U, _U, _U, _U, _U, inf, _P12, _N, _N],
    [inf, -_P12, _U, _U, -inf, -_P, -inf, _P, _U, _U, inf, _P12, _N, _N],
    [inf, -_P12, _U, _U, -inf, -0., -inf, 0., _U, _U, inf, _P12, _N, _N],
    [inf, -_P12, _U, _U, _U, _U, _U, _U, _U, _U, inf, _P12, _N, _N],
    [inf, -_P14, inf, -0., inf, -0., inf, 0., inf, 0., inf, _P14, inf, _N],
    [inf, _N, _N, _N, _N, _N, _N, _N, _N, _N, inf, _N, _N, _N]])

_SQRT_SPECIAL = _table([
    [inf, -inf, 0., -inf, 0., -inf, 0., inf, 0., inf, inf, inf, _N, inf],
    [inf, -inf, _U, _U, _U, _U, _U, _U, _U, _U, inf, inf, _N, _N],
    [inf, -inf, _U, _U, 0., -0., 0., 0., _U, _U, inf, inf, _N, _N],
    [inf, -inf, _U, _U, 0., -0., 0., 0., _U, _U, inf, inf, _N, _N],
    [inf, -inf, _U, _U, _U, _U, _U, _U, _U, _U, inf, inf, _N, _N],
    [inf, -inf, inf, -0., inf, -0., inf, 0., inf, 0., inf, inf, inf, _N],
    [inf, -inf, _N, _N, _N, _N, _N, _N, _N, _N, inf, inf, _N, _N]])

_RECT_SPECIAL = _table([
    [inf, _N, _U, _U, -inf, 0., -inf, -0., _U, _U, inf, _N, inf, _N],
    [_N, _N, _U, _U, _U, _U, _U, _U, _U, _U, _N, _N, _N, _N],
    [0., 0., _U, _U, -0., 0., -0., -0., _U, _U, 0., 0., 0., 0.],
    [0., 0., _U, _U, 0., -0., 0., 0., _U, _U, 0., 0., 0., 0.],
    [_N, _N, _U, _U, _U, _U, _U, _U, _U, _U, _N, _N, _N, _N],
    [inf, _N, _U, _U, inf, -0., inf, 0., _U, _U, inf, _N, inf, _N],
    [_N, _N, _N, _N, _N, 0., _N, 0., _N, _N, _N, _N, _N, _N]])


def _special(table, re, im):
    v = table[_special_type(re)][_special_type(im)]
    return _mk(v[0], v[1])


def sqrt(z, /):
    # cmath_sqrt_impl: by the symmetries from x, y >= 0, s = sqrt((x +
    # hypot(x, y)) / 2) taken as 2 sqrt(x/8 + hypot(x/8, y/8)), d = y / 2s;
    # subnormal parts scaled up first
    re, im = _c(z)
    if not (_finite(re) and _finite(im)):
        return _special(_SQRT_SPECIAL, re, im)
    if re == 0.0 and im == 0.0:
        return _mk(0.0, im)
    ax = abs(re)
    ay = abs(im)
    if ax < _DBL_MIN and ay < _DBL_MIN:
        ax = _cetta_ldexp(ax, _CM_SCALE_UP)
        s = _cetta_ldexp(_cetta_libm("sqrt", ax + _cetta_libm2("hypot", ax, _cetta_ldexp(ay, _CM_SCALE_UP))), _CM_SCALE_DOWN)
    else:
        ax /= 8.0
        s = 2.0 * _cetta_libm("sqrt", ax + _cetta_libm2("hypot", ax, ay / 8.0))
    d = ay / (2.0 * s)
    if re >= 0.0:
        return _mk(s, _copysign(d, im))
    return _mk(d, _copysign(s, im))


def exp(z, /):
    # cmath_exp_impl
    re, im = _c(z)
    if not (_finite(re) and _finite(im)):
        if _isinf(re) and _finite(im) and im != 0.0:
            if re > 0:
                r = _mk(_copysign(inf, _cetta_libm("cos", im)), _copysign(inf, _cetta_libm("sin", im)))
            else:
                r = _mk(_copysign(0.0, _cetta_libm("cos", im)), _copysign(0.0, _cetta_libm("sin", im)))
        else:
            r = _special(_EXP_SPECIAL, re, im)
        if _isinf(im) and (_finite(re) or (_isinf(re) and re > 0)):
            raise _math_error(_EDOM)
        return r
    if re > _CM_LOG_LARGE_DOUBLE:
        l = _cetta_libm("exp", re - 1.0)
        rr = l * _cetta_libm("cos", im) * e
        ri = l * _cetta_libm("sin", im) * e
    else:
        l = _cetta_libm("exp", re)
        rr = l * _cetta_libm("cos", im)
        ri = l * _cetta_libm("sin", im)
    if _isinf(rr) or _isinf(ri):
        raise _math_error(_ERANGE)
    return _mk(rr, ri)


def _c_log(re, im):
    # c_log: (real, imag, errno); log|z| by rescaling when |z| is huge or
    # subnormal, by log1p near 1
    if not (_finite(re) and _finite(im)):
        v = _LOG_SPECIAL[_special_type(re)][_special_type(im)]
        return v[0], v[1], 0
    ax = abs(re)
    ay = abs(im)
    if ax > _CM_LARGE_DOUBLE or ay > _CM_LARGE_DOUBLE:
        rr = _cetta_libm("log", _cetta_libm2("hypot", ax / 2.0, ay / 2.0)) + _M_LN2
    elif ax < _DBL_MIN and ay < _DBL_MIN:
        if ax > 0.0 or ay > 0.0:
            rr = _cetta_libm("log", _cetta_libm2("hypot", _cetta_ldexp(ax, 53), _cetta_ldexp(ay, 53))) - 53 * _M_LN2
        else:
            return -inf, _cetta_libm2("atan2", im, re), _EDOM
    else:
        h = _cetta_libm2("hypot", ax, ay)
        if 0.71 <= h and h <= 1.73:
            am = ax if ax > ay else ay
            an = ay if ax > ay else ax
            rr = _cetta_libm("log1p", (am - 1) * (am + 1) + an * an) / 2.0
        else:
            rr = _cetta_libm("log", h)
    return rr, _cetta_libm2("atan2", im, re), 0


_NO_BASE = object()


def log(z, base=_NO_BASE, /):
    # cmath_log_impl: c_log of z, divided by c_log of the base when given
    # (the errno of the last of them, or of the division)
    re, im, errno = _c_log(*_c(z))
    if base is not _NO_BASE:
        bre, bim, errno = _c_log(*_c(base))
        try:
            q = _mk(re, im) / _mk(bre, bim)
        except ZeroDivisionError:
            raise _math_error(_EDOM)
        re = q.real
        im = q.imag
    if errno:
        raise _math_error(errno)
    return _mk(re, im)


def log10(z, /):
    # cmath_log10_impl: c_log over the natural log of 10
    re, im, errno = _c_log(*_c(z))
    if errno:
        raise _math_error(errno)
    return _mk(re / _M_LN10, im / _M_LN10)


def phase(z, /):
    # cmath_phase_impl: atan2(imag, real); C's atan2 underflowing to zero (a
    # nonzero imaginary part over a finite real one) sets ERANGE, a range error
    re, im = _c(z)
    phi = _cetta_libm2("atan2", im, re)
    if phi == 0.0 and im != 0.0 and _finite(re):
        raise _math_error(_ERANGE)
    return phi


def _c_abs(re, im):
    # _Py_c_abs: (value, errno)
    if not (_finite(re) and _finite(im)):
        if _isinf(re):
            return abs(re), 0
        if _isinf(im):
            return abs(im), 0
        return nan, 0
    r = _cetta_libm2("hypot", re, im)
    return r, (0 if _finite(r) else _ERANGE)


def polar(z, /):
    # cmath_polar_impl: (abs(z), phase(z))
    re, im = _c(z)
    phi = _cetta_libm2("atan2", im, re)
    r, errno = _c_abs(re, im)
    if errno:
        raise _math_error(errno)
    return (r, phi)


def rect(r, phi, /):
    # cmath_rect_impl: r (cos phi + i sin phi); an infinite r at a finite
    # nonzero angle signed by its cos and sin, other special values from the
    # table (a nonzero r at an infinite angle EDOM)
    r = _real(r)
    phi = _real(phi)
    if not (_finite(r) and _finite(phi)):
        if _isinf(r) and _finite(phi) and phi != 0.0:
            if r > 0:
                z = _mk(_copysign(inf, _cetta_libm("cos", phi)), _copysign(inf, _cetta_libm("sin", phi)))
            else:
                z = _mk(-_copysign(inf, _cetta_libm("cos", phi)), -_copysign(inf, _cetta_libm("sin", phi)))
        else:
            z = _special(_RECT_SPECIAL, r, phi)
        if r != 0.0 and r == r and _isinf(phi):
            raise _math_error(_EDOM)
        return z
    if phi == 0.0:
        return _mk(r, r * phi)
    return _mk(r * _cetta_libm("cos", phi), r * _cetta_libm("sin", phi))


def isfinite(z, /):
    re, im = _c(z)
    return _finite(re) and _finite(im)


def isnan(z, /):
    re, im = _c(z)
    return re != re or im != im


def isinf(z, /):
    re, im = _c(z)
    return _isinf(re) or _isinf(im)


def isclose(a, b, *, rel_tol=1e-09, abs_tol=0.0):
    # cmath_isclose_impl: exactly equal, or no infinite part and the
    # distance within either tolerance
    ar, ai = _c(a)
    br, bi = _c(b)
    rel_tol = _real(rel_tol)
    abs_tol = _real(abs_tol)
    if rel_tol < 0.0 or abs_tol < 0.0:
        raise ValueError("tolerances must be non-negative")
    if ar == br and ai == bi:
        return True
    if _isinf(ar) or _isinf(ai) or _isinf(br) or _isinf(bi):
        return False
    diff = _c_abs(ar - br, ai - bi)[0]
    return (diff <= rel_tol * _c_abs(br, bi)[0]) or (diff <= rel_tol * _c_abs(ar, ai)[0]) or (diff <= abs_tol)
