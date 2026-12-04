def twice(f):
    def g(x):
        return f(f(x))
    return g
@twice
def inc(x):
    return x + 1
print(inc(5))
def tag(name):
    def deco(f):
        def wrapper(*args, **kwargs):
            return name + ":" + str(f(*args, **kwargs))
        return wrapper
    return deco
@tag("a")
@tag("b")
def add(x, y=1):
    return x + y
print(add(1), add(1, y=5), add(*[2, 3]))
calls = []
def log(f):
    calls.append(1)
    return f
@log
def one():
    return 1
@log
def two():
    return 2
print(len(calls), one() + two())
