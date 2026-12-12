def greet(name, punct="!", *, times=1):
    "Say hello."
    return ("hi " + name + punct) * times
print(greet.__name__, greet.__qualname__, greet.__doc__, greet.__defaults__, greet.__kwdefaults__, greet.__module__)
greet.calls = 3
print(greet.calls, greet.__dict__, repr(greet)[:15])
class K:
    def m(self):
        "method doc"
        return 1
    @property
    def p(self):
        "the p"
        return 2
print(K.m.__qualname__, K.m.__doc__, K.p.__doc__, K().p, (lambda: 0).__name__, (lambda: 0).__doc__)
fs = [lambda: 1, lambda: 1]
print(fs[0] is fs[1], fs[0] == fs[0], len({fs[0], fs[1]}))
def outer():
    x = 5
    def inner():
        return x
    return inner
print(outer().__closure__ is not None, outer().__name__, outer.__closure__)
