eg = ExceptionGroup("many", [ValueError(1), TypeError("t"), ValueError(2)])
print(repr(eg), str(eg), type(eg).__name__, eg.message, eg.exceptions)
print(type(BaseExceptionGroup("x", [ValueError()])).__name__, type(BaseExceptionGroup("x", [KeyboardInterrupt()])).__name__)
m, r = eg.split(ValueError)
print(repr(m), repr(r))
print(repr(eg.subgroup(TypeError)), eg.subgroup(KeyError))
print(repr(eg.split(lambda e: isinstance(e, ValueError) and e.args[0] == 2)))
nested = ExceptionGroup("outer", [ValueError("a"), ExceptionGroup("inner", [TypeError("b"), ValueError("c")])])
print(repr(nested.split(ValueError)))

def run(exc):
    try:
        raise exc
    except* ValueError as e:
        print("ValueError part:", repr(e))
    except* TypeError as e:
        print("TypeError part:", repr(e))

run(ExceptionGroup("g", [ValueError(1), TypeError(2)]))
run(ValueError("naked"))
try:
    run(ExceptionGroup("g", [ValueError(1), KeyError("k")]))
except ExceptionGroup as e:
    print("unhandled rest:", repr(e))

try:
    try:
        raise ExceptionGroup("g", [ValueError(1), TypeError(2)])
    except* ValueError:
        raise
    except* TypeError:
        raise RuntimeError("new")
except ExceptionGroup as e:
    print("combined:", repr(e))

try:
    try:
        raise ValueError("x")
    except* ValueError:
        raise KeyError("in handler")
except KeyError as e:
    print("naked raise:", repr(e))

for bad in (lambda: ExceptionGroup("m", []), lambda: ExceptionGroup("m", [1]), lambda: ExceptionGroup(1, [ValueError()]),
            lambda: ExceptionGroup("m", ValueError()), lambda: ExceptionGroup("m", [KeyboardInterrupt()])):
    try:
        bad()
    except (TypeError, ValueError) as e:
        print(type(e).__name__, e)
try:
    try:
        raise ValueError(1)
    except* ExceptionGroup:
        pass
except TypeError as e:
    print("TypeError", e)
try:
    try:
        raise ValueError(1)
    except* int:
        pass
except TypeError as e:
    print("TypeError", e)

try:
    raise ExceptionGroup("g", [ValueError(1)])
except* ValueError:
    print("handled; sys-level handled ok")
else:
    print("no")
finally:
    print("finally runs")
