#!/usr/bin/env python3
"""Compare the native raw-region scanner/printer with a byte-search reference."""

import ctypes as c
import itertools
import random
import re
import sys
import time

# A length that stands for "up to the first NUL"
NUL_TERMINATED = c.c_size_t(-1).value


class Region(c.Structure):
    _fields_ = [(name, c.c_size_t) for name in
                ("start", "name_end", "body_start", "body_end", "end", "fence_depth", "error_offset")]


class Name(c.Structure):
    _fields_ = [("at", c.c_size_t), ("length", c.c_size_t)]


def reference(data, start):
    opener = re.match(rb'([^\x00-\x20\x7f#"$;()\[\]{}]+)(#+)"', data[start:])
    if not opener:
        return 0, None
    body_start = start + opener.end()
    depth = len(opener[2])
    end = data.find(b'"' + b'#' * depth, body_start)
    try:
        data[body_start:end if end >= 0 else len(data)].decode("utf-8")
    except UnicodeDecodeError as error:
        return (2 if end < 0 and error.reason == "unexpected end of data" else 3), None
    if end < 0:
        return 2, None
    return 1, (start, start + len(opener[1]), body_start, end, end + 1 + depth, depth)


def main(path):
    native = c.CDLL(path)
    native.cetta_raw_source_scan.argtypes = [c.c_char_p, c.c_size_t, c.c_size_t, c.POINTER(Region)]
    native.cetta_raw_source_scan.restype = c.c_int
    native.cetta_raw_source_render.argtypes = [c.c_char_p, c.c_size_t, c.c_size_t,
                                             c.c_void_p, c.c_size_t, c.POINTER(c.c_size_t)]
    native.cetta_raw_source_render.restype = c.c_bool
    native.cetta_raw_source_variables.argtypes = [c.c_char_p, c.c_size_t,
                                                  c.POINTER(c.POINTER(Name)), c.POINTER(c.c_size_t)]
    native.cetta_raw_source_variables.restype = c.c_bool
    libc = c.CDLL(None)
    libc.free.argtypes = [c.c_void_p]
    checks = 0

    def check(data, start):
        nonlocal checks
        region = Region()
        actual = native.cetta_raw_source_scan(data, len(data), start, c.byref(region))
        expected, fields = reference(data, start)
        assert actual == expected, (data, start, actual, expected)
        if fields:
            assert tuple(getattr(region, name) for name, _ in Region._fields_[:6]) == fields
        if b'\0' not in data:
            unbounded = Region()
            assert native.cetta_raw_source_scan(data, NUL_TERMINATED, start, c.byref(unbounded)) == actual, data
            assert bytes(unbounded) == bytes(region), (data, start)
        checks += 1

    def variables(body):
        names, count = c.POINTER(Name)(), c.c_size_t()
        assert native.cetta_raw_source_variables(body, len(body), c.byref(names), c.byref(count))
        found = [body[names[i].at:names[i].at + names[i].length] for i in range(count.value)]
        libc.free(names)
        return found

    for length in range(6):
        for chars in itertools.product((b'"', b'#', b'\\', b';', b'\0'), repeat=length):
            body = b''.join(chars)
            for preferred in (0, 1, 3):
                needed = c.c_size_t()
                assert native.cetta_raw_source_render(body, len(body), preferred, None, 0, c.byref(needed))
                output = c.create_string_buffer(needed.value)
                assert native.cetta_raw_source_render(body, len(body), preferred, output,
                                                     needed.value, c.byref(needed))
                rendered = output.raw
                depth = max(1, preferred)
                while b'"' + b'#' * depth in body:
                    depth += 1
                assert rendered == b'r' + b'#' * depth + b'"' + body + b'"' + b'#' * depth
                check(b'xx' + rendered + b'\xff', 2)
            for depth in (1, 2, 3):
                check(b'r' + b'#' * depth + b'"' + body, 0)
    for body in ('∀🌱', '\r\n  python("quoted")\n', 'x\x00y'):
        full = b'r#"' + body.encode() + b'"#'
        for stop in range(len(full) + 1):
            check(full[:stop], 0)
    for opener in (b'Terms#"', b'a.b:c##"', b'\xe2\x88\x80#"', b'#"', b'$x#"', b'(r#"', b' r#"', b'r"', b'r#x"'):
        for rest in (b'x"#', b'x"##', b'"#"##', b'x'):
            check(opener + rest, 0)
    pieces = [b'$x', b'$y', b"$x'", b'$1', b'$$', b'$', b' ', b'x', b'$x1', '$β'.encode(), b'"']
    names = re.compile(r"\$([A-Za-z_β][A-Za-z_β0-9']*)")
    draw = random.Random(1)
    for _ in range(2000):
        body = b''.join(draw.choice(pieces) for _ in range(draw.randrange(30)))
        wanted = [name.encode() for name in names.findall(body.decode())]
        assert variables(body) == list(dict.fromkeys(wanted)), body
    # Every name is new: the work grows with their number, not with its square.
    many = [b'v%d' % i for i in range(300000)]
    began = time.process_time()
    assert variables(b' '.join(b'$' + name for name in many + many[:1000])) == many
    assert time.process_time() - began < 20
    for invalid in (b'\xc0\xaf', b'\xed\xa0\x80', b'\xf4\x90\x80\x80', b'\x80', b'\xe2x'):
        check(b'r#"' + invalid, 0)
        check(b'r#"' + invalid + b'"#', 0)
    print(f"RawSourceRegion: {checks} independent scanner comparisons; printer minimality and roundtrips pass")


if __name__ == "__main__":
    main(sys.argv[1])
