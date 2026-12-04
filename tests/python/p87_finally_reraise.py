try:
    try:
        raise ValueError("first")
    finally:
        print("cleanup")
except ValueError as e:
    print("got", e)
try:
    raise KeyError("k")
finally:
    print("last words")
