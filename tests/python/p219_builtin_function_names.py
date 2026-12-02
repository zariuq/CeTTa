class L(list):
    pass


for f in (len, print, [].append, L().append, dict.fromkeys, dict.__new__, str.maketrans, object.__new__, int.from_bytes, (1).bit_length, "".join):
    print(type(f).__name__, repr(f.__name__), repr(f.__qualname__), repr(f.__module__), type(f.__self__).__name__, getattr(f.__self__, "__name__", f.__self__) if isinstance(f.__self__, type) or type(f.__self__).__name__ == "module" else "")
