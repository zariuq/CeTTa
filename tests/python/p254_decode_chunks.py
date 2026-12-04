# TextIOWrapper decode-error positions across 8192-byte chunk boundaries,
# matching CPython's read(), read(n), readline(), incremental UTF-8, and CRLF.

def write_bin(name, data):
    with open(name, "wb") as f:
        f.write(data)

def check_err(label, name, fn):
    with open(name, "r", encoding="utf-8") as f:
        try:
            r = fn(f)
            print(label, "OK", len(r) if isinstance(r, str) else r)
        except UnicodeDecodeError as e:
            print(label, "ERR", e.start, e.end, len(e.object), repr(e.reason))

write_bin("_c_at10.dat", b"a" * 10 + b"\xff" + b"b" * 10)
check_err("at10_read", "_c_at10.dat", lambda f: f.read())
check_err("at10_r5", "_c_at10.dat", lambda f: f.read(5))

write_bin("_c_8192.dat", b"a" * 8192 + b"\xff" + b"b" * 10)
check_err("8192_read", "_c_8192.dat", lambda f: f.read())
check_err("8192_r5_read", "_c_8192.dat", lambda f: (f.read(5), f.read()))
check_err("8192_rl", "_c_8192.dat", lambda f: f.readline())

with open("_c_8192.dat", "r", encoding="utf-8") as f:
    p1 = f.read(5)
    t1 = f.tell()
    try:
        f.read()
    except UnicodeDecodeError as e:
        print("8192_retry1", len(p1), t1, e.start, e.end, len(e.object))
    p2 = f.read()
    print("8192_retry2", len(p2))

write_bin("_c_9000.dat", b"a" * 9000 + b"\xff" + b"b" * 10)
check_err("9000_read", "_c_9000.dat", lambda f: f.read())
check_err("9000_r5_read", "_c_9000.dat", lambda f: (f.read(5), f.read()))

write_bin("_c_straddle.dat", b"a" * 8191 + b"\xc3\xa9" + b"c" * 5 + b"\xff" + b"d" * 5)
check_err("straddle_r5_read", "_c_straddle.dat", lambda f: (f.read(5), f.read()))
with open("_c_straddle.dat", "r", encoding="utf-8", errors="replace") as f:
    a = f.read(5)
    b = f.read()
    print("straddle_replace", len(a), len(b), repr(b[8185:]))

write_bin("_c_eof.dat", b"a" * 8191 + b"\xc3")
check_err("eof_r5_read", "_c_eof.dat", lambda f: (f.read(5), f.read()))
check_err("eof_r8192", "_c_eof.dat", lambda f: f.read(8192))

write_bin("_c_bad_trail.dat", b"\xff" + b"a" * 8190 + b"\xc3")
check_err("bad_trail_r5", "_c_bad_trail.dat", lambda f: f.read(5))

write_bin("_c_17000.dat", b"a" * 17000 + b"\xff" + b"b" * 10)
check_err("17000_rl", "_c_17000.dat", lambda f: f.readline())
check_err("17000_r17005", "_c_17000.dat", lambda f: f.read(17005))
check_err("17000_r5_r17000", "_c_17000.dat", lambda f: (f.read(5), f.read(17000)))

write_bin("_c_crlf.dat", b"a" * 8191 + b"\r\n" + b"b" * 5)
with open("_c_crlf.dat", "r", encoding="utf-8") as f:
    s1 = f.read(8191)
    s2 = f.read(5)
    print("crlf_straddle", len(s1), repr(s2))
