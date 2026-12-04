def add(a, b):
    return a + b

def fib(n):
    if n < 2:
        return n
    return fib(n - 1) + fib(n - 2)

def noret(x):
    y = x * 2

print(add(2, 3), fib(15), noret(4))
def fact(n):
    r = 1
    while n > 1:
        r *= n
        n -= 1
    return r
print(fact(25))
