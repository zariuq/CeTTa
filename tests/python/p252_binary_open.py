# Binary-mode open() and io.BytesIO: buffered, unbuffered, seek/tell/truncate,
# readinto, non-UTF-8 byte roundtrips, and error cases.
import io

raw = bytes(range(256))
with open("_bin_all.dat", "wb") as f:
    print(type(f).__name__, f.mode, f.readable(), f.writable(), f.seekable(), f.isatty())
    print("W:", f.write(raw[:100]), f.write(bytearray(raw[100:200])), f.write(memoryview(raw)[200:]))
    print("TELL:", f.tell())

with open("_bin_all.dat", "rb") as f:
    print(type(f).__name__, f.mode, f.readable(), f.writable(), f.seekable())
    got = f.read()
    print("ROUNDTRIP:", got == raw, len(got), f.tell())
    print("SEEK_CUR:", f.seek(-10, io.SEEK_CUR), f.read(4))
    print("SEEK_END:", f.seek(-3, io.SEEK_END), f.read())
    print("SEEK_SET:", f.seek(0), f.read(5))
    ba = bytearray(6)
    n1 = f.readinto(ba)
    print("READINTO_BA:", n1, ba)
    mv = memoryview(ba)[1:4]
    n2 = f.readinto(mv)
    print("READINTO_MV:", n2, ba)

with open("_bin_lines.dat", "wb") as f:
    f.writelines([b"first\n", b"second\r\n", b"\x00\xff\x80\n", b"last"])

with open("_bin_lines.dat", "rb") as f:
    print("RL1:", f.readline())
    print("RL2:", f.readline(4), f.readline())
    print("RLS:", f.readlines())
    f.seek(0)
    print("ITER:", [line for line in f])

with open("_bin_lines.dat", "ab") as f:
    print("AB_START:", f.mode, f.tell())
    f.write(b"_tail")
with open("_bin_lines.dat", "rb") as f:
    print("AB_END:", f.read()[-9:])

with open("_bin_rw.dat", "w+b") as f:
    print("RW:", type(f).__name__, f.mode, f.readable(), f.writable())
    f.write(b"abcdef")
    f.seek(2)
    f.write(b"XY")
    f.seek(0)
    print("RW_MID:", f.read())
    f.truncate(4)
    f.seek(0)
    print("RW_TRUNC:", f.read())
    f.seek(6)
    f.write(b"Z")
    f.seek(0)
    print("RW_SPARSE:", f.read())

with open("_bin_rw.dat", "r+b", buffering=0) as f:
    print("FILEIO:", type(f).__name__, f.mode, f.closefd)
    print("FILEIO_READ:", f.read(4), f.readall())

with open("_bin_excl.dat", "xb") as f:
    f.write(b"\xfe\xed")
print("XB:", open("_bin_excl.dat", "rb").read())

bio = io.BytesIO(b"alpha\nbeta\ngamma")
print("BIO:", type(bio).__name__, bio.readline(), bio.read(5), bio.tell())
bio.seek(0, io.SEEK_END)
bio.write(b"!")
print("BIO_VAL:", bio.getvalue())
bio.truncate(10)
print("BIO_TRUNC:", bio.getvalue())

for fn in (
    lambda: open("_bin_excl.dat", "xb"),
    lambda: open("_bin_missing.dat", "rb"),
    lambda: open("_bin_all.dat", "rb", encoding="utf-8"),
    lambda: open("_bin_all.dat", "rb", errors="strict"),
    lambda: open("_bin_all.dat", "rb", newline="\n"),
    lambda: open("_bin_all.dat", "r", buffering=0),
    lambda: open("_bin_all.dat", "rb").write(b"x"),
    lambda: open("_bin_tmp.dat", "wb").read(),
    lambda: open("_bin_all.dat", "wb").write("text"),
    lambda: open("_bin_all.dat", "rb").readinto(b"ro"),
    lambda: bio.seek(-1),
):
    try:
        fn()
    except Exception as e:
        print(type(e).__name__, e)
