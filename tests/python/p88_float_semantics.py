try:
    print('7 / 2', "->", repr(7 / 2))
except Exception as e:
    print('7 / 2', "!!", type(e).__name__ + ":", e)
try:
    print('1 / 3', "->", repr(1 / 3))
except Exception as e:
    print('1 / 3', "!!", type(e).__name__ + ":", e)
try:
    print('1.0 / 0', "->", repr(1.0 / 0))
except Exception as e:
    print('1.0 / 0', "!!", type(e).__name__ + ":", e)
try:
    print('1 / 0', "->", repr(1 / 0))
except Exception as e:
    print('1 / 0', "!!", type(e).__name__ + ":", e)
try:
    print('1.0 // 0', "->", repr(1.0 // 0))
except Exception as e:
    print('1.0 // 0', "!!", type(e).__name__ + ":", e)
try:
    print('1.0 % 0', "->", repr(1.0 % 0))
except Exception as e:
    print('1.0 % 0', "!!", type(e).__name__ + ":", e)
try:
    print('1 % 0', "->", repr(1 % 0))
except Exception as e:
    print('1 % 0', "!!", type(e).__name__ + ":", e)
try:
    print('0.0 ** -1', "->", repr(0.0 ** -1))
except Exception as e:
    print('0.0 ** -1', "!!", type(e).__name__ + ":", e)
try:
    print('2 ** -1', "->", repr(2 ** -1))
except Exception as e:
    print('2 ** -1', "!!", type(e).__name__ + ":", e)
try:
    print('10 ** 20 / 10 ** 19', "->", repr(10 ** 20 / 10 ** 19))
except Exception as e:
    print('10 ** 20 / 10 ** 19', "!!", type(e).__name__ + ":", e)
try:
    print('repr(0.1 + 0.2)', "->", repr(repr(0.1 + 0.2)))
except Exception as e:
    print('repr(0.1 + 0.2)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(1e16)', "->", repr(repr(1e16)))
except Exception as e:
    print('repr(1e16)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(1e-5)', "->", repr(repr(1e-5)))
except Exception as e:
    print('repr(1e-5)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(123456789.0)', "->", repr(repr(123456789.0)))
except Exception as e:
    print('repr(123456789.0)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(-0.0)', "->", repr(repr(-0.0)))
except Exception as e:
    print('repr(-0.0)', "!!", type(e).__name__ + ":", e)
try:
    print("repr(float('inf'))", "->", repr(repr(float('inf'))))
except Exception as e:
    print("repr(float('inf'))", "!!", type(e).__name__ + ":", e)
try:
    print("repr(float('nan'))", "->", repr(repr(float('nan'))))
except Exception as e:
    print("repr(float('nan'))", "!!", type(e).__name__ + ":", e)
try:
    print('repr(1e22)', "->", repr(repr(1e22)))
except Exception as e:
    print('repr(1e22)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(5e-324)', "->", repr(repr(5e-324)))
except Exception as e:
    print('repr(5e-324)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(2.0 ** 53)', "->", repr(repr(2.0 ** 53)))
except Exception as e:
    print('repr(2.0 ** 53)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(0.0001)', "->", repr(repr(0.0001)))
except Exception as e:
    print('repr(0.0001)', "!!", type(e).__name__ + ":", e)
try:
    print('repr(1.5e300)', "->", repr(repr(1.5e300)))
except Exception as e:
    print('repr(1.5e300)', "!!", type(e).__name__ + ":", e)
try:
    print('str(2.5)', "->", repr(str(2.5)))
except Exception as e:
    print('str(2.5)', "!!", type(e).__name__ + ":", e)
try:
    print('7 // 2.0', "->", repr(7 // 2.0))
except Exception as e:
    print('7 // 2.0', "!!", type(e).__name__ + ":", e)
try:
    print('-7 // 2.0', "->", repr(-7 // 2.0))
except Exception as e:
    print('-7 // 2.0', "!!", type(e).__name__ + ":", e)
try:
    print('-7 % 2.0', "->", repr(-7 % 2.0))
except Exception as e:
    print('-7 % 2.0', "!!", type(e).__name__ + ":", e)
try:
    print('7.5 % -2', "->", repr(7.5 % -2))
except Exception as e:
    print('7.5 % -2', "!!", type(e).__name__ + ":", e)
try:
    print('2 ** 0.5', "->", repr(2 ** 0.5))
except Exception as e:
    print('2 ** 0.5', "!!", type(e).__name__ + ":", e)
try:
    print('int(2.7)', "->", repr(int(2.7)))
except Exception as e:
    print('int(2.7)', "!!", type(e).__name__ + ":", e)
try:
    print('int(-2.7)', "->", repr(int(-2.7)))
except Exception as e:
    print('int(-2.7)', "!!", type(e).__name__ + ":", e)
try:
    print('round(2.5)', "->", repr(round(2.5)))
except Exception as e:
    print('round(2.5)', "!!", type(e).__name__ + ":", e)
try:
    print('round(3.5)', "->", repr(round(3.5)))
except Exception as e:
    print('round(3.5)', "!!", type(e).__name__ + ":", e)
try:
    print('round(-0.5)', "->", repr(round(-0.5)))
except Exception as e:
    print('round(-0.5)', "!!", type(e).__name__ + ":", e)
try:
    print('round(2.675, 2)', "->", repr(round(2.675, 2)))
except Exception as e:
    print('round(2.675, 2)', "!!", type(e).__name__ + ":", e)
try:
    print('round(1234.5, -2)', "->", repr(round(1234.5, -2)))
except Exception as e:
    print('round(1234.5, -2)', "!!", type(e).__name__ + ":", e)
try:
    print("float('1_0.5')", "->", repr(float('1_0.5')))
except Exception as e:
    print("float('1_0.5')", "!!", type(e).__name__ + ":", e)
try:
    print("float(' 2 ')", "->", repr(float(' 2 ')))
except Exception as e:
    print("float(' 2 ')", "!!", type(e).__name__ + ":", e)
try:
    print("float('-Infinity')", "->", repr(float('-Infinity')))
except Exception as e:
    print("float('-Infinity')", "!!", type(e).__name__ + ":", e)
try:
    print("float('abc')", "->", repr(float('abc')))
except Exception as e:
    print("float('abc')", "!!", type(e).__name__ + ":", e)
try:
    print('2**53 + 1 == 2.0**53', "->", repr(2**53 + 1 == 2.0**53))
except Exception as e:
    print('2**53 + 1 == 2.0**53', "!!", type(e).__name__ + ":", e)
try:
    print('2**53 == 2.0**53', "->", repr(2**53 == 2.0**53))
except Exception as e:
    print('2**53 == 2.0**53', "!!", type(e).__name__ + ":", e)
try:
    print('10**400 > 1e308', "->", repr(10**400 > 1e308))
except Exception as e:
    print('10**400 > 1e308', "!!", type(e).__name__ + ":", e)
try:
    print('1.0 == True', "->", repr(1.0 == True))
except Exception as e:
    print('1.0 == True', "!!", type(e).__name__ + ":", e)
try:
    print('abs(-2.5)', "->", repr(abs(-2.5)))
except Exception as e:
    print('abs(-2.5)', "!!", type(e).__name__ + ":", e)
try:
    print('divmod(7.5, 2)', "->", repr(divmod(7.5, 2)))
except Exception as e:
    print('divmod(7.5, 2)', "!!", type(e).__name__ + ":", e)
try:
    print('0.1 + 0.2 == 0.3', "->", repr(0.1 + 0.2 == 0.3))
except Exception as e:
    print('0.1 + 0.2 == 0.3', "!!", type(e).__name__ + ":", e)
try:
    print('float(10**400)', "->", repr(float(10**400)))
except Exception as e:
    print('float(10**400)', "!!", type(e).__name__ + ":", e)
try:
    print('3 * 1.5', "->", repr(3 * 1.5))
except Exception as e:
    print('3 * 1.5', "!!", type(e).__name__ + ":", e)
try:
    print('True + 0.5', "->", repr(True + 0.5))
except Exception as e:
    print('True + 0.5', "!!", type(e).__name__ + ":", e)
try:
    print('1e308 * 10', "->", repr(1e308 * 10))
except Exception as e:
    print('1e308 * 10', "!!", type(e).__name__ + ":", e)
try:
    print("int(float('inf'))", "->", repr(int(float('inf'))))
except Exception as e:
    print("int(float('inf'))", "!!", type(e).__name__ + ":", e)
try:
    print("int(float('nan'))", "->", repr(int(float('nan'))))
except Exception as e:
    print("int(float('nan'))", "!!", type(e).__name__ + ":", e)
try:
    print('max(1, 2.0)', "->", repr(max(1, 2.0)))
except Exception as e:
    print('max(1, 2.0)', "!!", type(e).__name__ + ":", e)
try:
    print('min(2.0, 2)', "->", repr(min(2.0, 2)))
except Exception as e:
    print('min(2.0, 2)', "!!", type(e).__name__ + ":", e)
try:
    print('round(0.5)', "->", repr(round(0.5)))
except Exception as e:
    print('round(0.5)', "!!", type(e).__name__ + ":", e)
try:
    print('round(1.5)', "->", repr(round(1.5)))
except Exception as e:
    print('round(1.5)', "!!", type(e).__name__ + ":", e)
try:
    print('float(5)', "->", repr(float(5)))
except Exception as e:
    print('float(5)', "!!", type(e).__name__ + ":", e)
try:
    print('-(-0.0)', "->", repr(-(-0.0)))
except Exception as e:
    print('-(-0.0)', "!!", type(e).__name__ + ":", e)
try:
    print('5 - 5.0', "->", repr(5 - 5.0))
except Exception as e:
    print('5 - 5.0', "!!", type(e).__name__ + ":", e)
