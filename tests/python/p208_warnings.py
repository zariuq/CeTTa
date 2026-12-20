import warnings
def f():
    warnings.warn("careful", DeprecationWarning, stacklevel=2)
f()
warnings.warn("plain")
warnings.warn("plain")
x = ~True
print(x, "__warningregistry__" in globals())
with warnings.catch_warnings(record=True) as w:
    warnings.simplefilter("always")
    warnings.warn("recorded", RuntimeWarning)
    warnings.warn(UserWarning("instance"))
print([(str(m.message), m.category.__name__, m.lineno) for m in w])
print(len(warnings.filters), warnings.filters[0][0], warnings.filters[0][2].__name__)
with warnings.catch_warnings():
    warnings.simplefilter("error")
    try:
        warnings.warn("boom", UserWarning)
    except UserWarning as e:
        print("raised", e)
    try:
        warnings.warn("bad", category=int)
    except TypeError as e:
        print(e)
print(warnings.formatwarning("m", UserWarning, "file.py", 3, "line text"), end="")
warnings.simplefilter("ignore")
warnings.warn("hidden")
print("done")
