def f():
    raise ExceptionGroup("g", [ValueError(1), ExceptionGroup("in", [TypeError(2)])])
try:
    f()
except* TypeError:
    raise RuntimeError("r")
